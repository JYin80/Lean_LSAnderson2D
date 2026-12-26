# The paper on the band edges and the Lean library AndersonEdge

The document has three parts: Part I, the main statements, §§1–10 and §§72–75; Part II, the two estimates on periodic squares and the proof of the lower bound, §§11–43; Part III, the proof of the upper bound and of the scaling limit, §§44–71. References such as "Section 3" or "3.2" inside a part are to the headings of that part; "§n" is a section of the paper. All numbers and labels are those of version 1 of the paper.

The fourteen main results are proved without hypotheses (Part I, Section 1). No result of another work is assumed. Where a Lean statement is weaker in form than a printed one, the difference concerns an internal statement, and the main results are not affected; each part lists these places by the kind of the difference. Some internal statements have an error `o(1)` that is not asserted to be uniform in earlier scales, because each user fixes the scales first.

# Part I. Main statements, the exterior scale, the windows between the edges and the counts

This part compares

> Fan Yang and Jun Yin, *The localization scale of the planar Gaussian Anderson model across the band edges* (draft of 16 December 2026; [hexagon:2612.03368](https://hexagonmath.org/2612.03368), version 1)

with its Lean 4 / Mathlib formalization in this repository, for §§1–10 (main statements, exterior scale, comparison of meshes, density profile, periodic criterion) and §§72–75 (proof of the main results, windows between the two edges, counts, absorption). Results and equations are cited by their number in the PDF and their TeX label. Files are relative to the folder `AndersonEdge/`, and all declarations live in the namespace `AndersonEdge`. In a table, names from several files are separated by semicolons, and the files follow in the same order. A name in brackets [ ] after a number is a TeX label.

Words used for the relation between a statement and its Lean form:

- *same*: the same statement up to notation and the conventions of Section 1.3;
- *equivalent*: a different but equivalent formulation;
- *stronger*, *weaker*: the Lean statement implies, or is implied by, the printed one; a weaker form is always followed by the reason why it suffices;
- *split*: the printed statement is the conjunction of the listed Lean statements;
- *definition*: the formula introduces a notation, and the Lean object is a definition.

## 1. What is proved

### 1.1 The main statements

The library proves the fourteen main results of the paper as thirteen Lean theorems (Theorem 33 and Corollary 35 are one proposition).

| paper | proposition | theorem | file of the theorem | relation |
|---|---|---|---|---|
| Theorem 1 [th:scales] | `ScalesTarget` | `scales_holds` | `Public/Main.lean` | equivalent |
| Theorem 2 [th:law] | `LawTarget` | `law_holds` | `Public/Final.lean` | equivalent |
| Theorem 3 [th:density] | `DensityTarget` | `density_unconditional` | `Public/Main.lean` | equivalent |
| Corollary 4 [th:edge] | `EdgeTarget` | `edge_holds` | `Public/Main.lean` | equivalent |
| Corollary 5 [cor:band] | `BandTarget` | `band_holds` | `Public/Main.lean` | same |
| Theorem 6 [main:rare] | `RareTarget` | `rare_holds` | `Plane/Rare.lean` | equivalent |
| Theorem 7 [main:lattice] | `LatticeTarget` | `lattice_holds` | `High/Lattice.lean` | stronger |
| Theorem 8 [main:decay] | `DecayTarget` | `decay_holds` | `Decay/Theorem.lean` | equivalent |
| Corollary 9 [cor:global] | `GlobalTarget` | `global_holds` | `Public/Main.lean` | equivalent |
| Theorem 31 [tube:thm] | `TubeTarget` | `tube_holds` | `Tube/Main.lean` | equivalent |
| Theorem 33 [pow:main] and Corollary 35 [flow:main] | `WidthTarget` | `width_unconditional` | `Public/Main.lean` | equivalent |
| Theorem 34 [up:thm] | `CoreTarget` | `core_unconditional` | `Public/Main.lean` | stronger |
| Proposition 37 [up:dense] | `DenseTarget` | `denseAbsorption` | `Dense/Main.lean` | stronger |

The thirteen propositions are definitions in `AndersonEdge/MainDefs.lean`. That file imports only Mathlib and contains every definition on which their meaning depends. They have no parameters, and the thirteen theorems have no hypotheses: each has the form `theorem scales_holds : ScalesTarget`.

No external result is assumed. What the paper cites from the literature is proved in this library, taken from Mathlib, or taken from the library Anderson2D. Anderson2D is the formalization of the companion paper of the same authors, *The localization scale of the planar Gaussian Anderson model throughout the bulk*. Its main theorem `Anderson2D.bulkTheorem_holds` (`Anderson2D/Statement/Main.lean`) has no hypotheses either. It enters twice in this part: Corollary 5 [cor:band] (through `bulk_tails` (`Assembly/BulkTails.lean`)) and the central interval in Corollary 9 [cor:global] (`var_bulk` (`Global/Outer.lean`)). The definitions of the model in `MainDefs.lean` are copies of those of Anderson2D; the file `Bridge.lean` proves that they agree, for example `planeKernel_eq` (`Bridge.lean`).

One displayed estimate of the paper belongs to none of these theorems: (11.4) [eq:S1], the bound e^{−Du}, for arbitrary D, of the ratio of the states with radius below a small multiple of √(M/u), is not among the proved statements.

### 1.2 How the theorems are assembled

The three theorems of §2 that describe the transition are assembled in `Public/`, following §72 [assembly]:

- Theorem 1 [th:scales] is `scales_of` (`Public/Scales.lean`) applied to Proposition 15 [pr:lower] (`lower_holds` (`Assembly/Main.lean`)), Proposition 16 [pr:upper] (`upper_stmt` (`Assembly/MarkedDecay.lean`)) and the two last periodic tests, §65.5 [ss:last-scale:5] (`lastTest` (`Final/Last.lean`)) and §66.3 [ss:growing:3] (`growTest` (`Final/Grow.lean`)).
- Theorem 2 [th:law] is `law_of` (`Public/Law.lean`) with the same inputs except Proposition 16, and the conditional estimate `condLaw_of` (`Public/Radius.lean`).
- Theorem 3 [th:density] needs only the two periodic tests.
- Corollary 4 [th:edge] follows from Theorem 1 [th:scales] alone (`edgeTarget_of_scalesTarget` (`Assembly/EdgeOfScales.lean`)), and Corollary 5 [cor:band] from Corollary 4 and the bulk theorem (`bandTarget_of_edgeTarget` (`Assembly/BandOfEdge.lean`)).
- Corollary 9 [cor:global] is `global_of` (`Global/Main.lean`) applied to (67.1) [eq:commonblock] on the inward strip and to its version at bounded energies.
- Theorem 33 [pow:main], Theorem 34 [up:thm] and Corollary 35 [flow:main] use the first bound of (68.8) [disp:lower:7] (`smallRadiusBound` (`Public/Main.lean`)).
- Theorems 6 [main:rare], 7 [main:lattice], 8 [main:decay] and 31 [tube:thm] and Proposition 37 [up:dense] do not use the propagation argument of the middle parts of the paper.

### 1.3 Conventions

- **Disorder.** `lam` is λ > 0, and M = λ⁻² is `invDisorder lam`. Corollaries 4 and 5 are stated in M, as in the paper. The potential is written `ω x / √M` with independent standard Gaussian variables `ω x`, which is λV_x.
- **Torus.** The torus of side l is `Site l = ZMod l × ZMod l` with `l > 0`. On the sides one and two the four steps of the walk are counted with multiplicity. The law of the potential is the product measure `noiseLaw l`.
- **Plane.** The plane is `Plane = ℤ × ℤ`, with the infinite product measure `planeLaw`. The unbounded operator is not defined as such: eigenvectors are square-summable solutions of the pointwise equation (`IsPlaneEigen`), and the spectral measures `planeKernel M ω y x` are the complex measures whose Stieltjes transforms are the square-summable columns of the resolvent (`IsSpectralKernel`). They exist for every sample, `planeKernel_spec` (`Bridge.lean`).
- **Both spaces at once.** Most clauses quantify over `X : Space`, which is the plane or a torus. `X.SideGE S` says that the torus has side at least S, and is no condition on the plane.
- **Edges.** `sg` with `IsEdgeSign sg` is 1 or −1 and selects the edge. The set of physical energies ±(B_λ − λ²v), v ∈ I, is `branchSet sg lam I`. Every clause holds for both signs, on tori of either parity.
- **States.** A sum over the states in J runs over the eigenvalues in J, with one unit eigenvector for each eigenvalue: `torusSum` and `planeSum` take the supremum over the unit eigenvectors of that eigenvalue. When the eigenvalue is simple this is the value at its eigenvector. On tori the spectrum is almost surely simple, and `torusSum_eq_frame` (`Bridge.lean`) gives the sum over an orthonormal eigenbasis. On the plane the simplicity of the eigenvalues is part of the theorems.
- **Marks.** The intensity ν_F of (2.4) [eq:intensity] is defined for conditions F on the energy and the radius. The conditions on the shape of the state in Theorems 6 [main:rare] and 7 [main:lattice] use the separate definition `Space.FarBound`. These are the only conditions that occur in the paper.
- **Extended values.** Intensities, counts and variations have values in [0, ∞] and are lower integrals; they need no integrability premise. The statements about ratios include that the numerator is almost everywhere measurable and that the denominator is positive and finite.
- **Totalized functions.** In Lean every function is total: the inverse of a singular matrix, the integral of a nonintegrable function and a quotient by zero have the value zero. Where this could make a bound empty, the statement also contains the invertibility, the integrability or the positivity. The radius of a unit vector is the least natural number that passes the half-mass test, and `torusRadius_tests` (`Bridge.lean`) compares it with real cutoffs.
- **Limits.** "For sufficiently small λ" is a threshold `lam₀` in each clause, placed after the parameters on which it may depend. A sequence with v = B_λ + h²(1 + o(1)) is replaced by a fixed neighbourhood `δ` and thresholds. "Uniformly for all Borel sets" is a quantifier over measurable sets.
- **Constants.** One set of constants serves all clauses of a theorem where the paper announces this.

## 2. The main statements in Lean

### 2.1 Theorem 1 [th:scales]

```lean
def ScalesTarget : Prop :=
  ∃ d₀ u₀ c C B : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ 1 < u₀ ∧ 0 < c ∧ c < C ∧ 0 < B ∧
    -- (i)
    (∃ lam₀ > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ u : ℝ, u₀ ≤ u →
      u ≤ edgeShift lam + invDisorder lam * d₀ →
      ∀ I ⊆ Set.Icc (u - 1) (u + 1) ∩ Set.Iic (edgeShift lam + invDisorder lam * d₀),
      ∀ X : Space,
        (X.SideGE (Real.exp (B * (1 + u)) / lam) →
          X.BothTail (invDisorder lam) (branchSet sg lam I)
            (fun _ r => lam * r < Real.exp (c * u)) (Real.exp (-c * u))) ∧
        X.BothTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => Real.exp (C * u) < lam * r) (Real.exp (-Real.exp (c * u)))) ∧
    -- (ii)
    (∀ U ε : ℝ, 0 < U → 0 < ε → ∃ b b' : ℝ, 0 < b ∧ b < b' ∧ ∃ lam₀ > (0 : ℝ), ∃ S : ℝ,
      ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc (-U) U,
      ∀ X : Space, X.SideGE (S / lam) →
        X.BothTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => ¬(b ≤ lam * r ∧ lam * r ≤ b')) ε) ∧
    -- (iii)
    ((∃ Q, IsGroundState Q) ∧ ∀ Q, IsGroundState Q → ∀ ε > (0 : ℝ),
      ∃ cε > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∃ s₀ S : ℝ, 0 < s₀ ∧ ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ h₀ →
      ∀ sg, IsEdgeSign sg → ∀ I, MeasurableSet I → 0 < volume I → (∀ v ∈ I, |v + s| ≤ δ * s) →
      ∀ X : Space, X.SideGE (S / (lam * Real.sqrt s)) →
        X.IntensityTail (invDisorder lam) (branchSet sg lam I)
          (fun _ r => ε < |lam * Real.sqrt s * r - squareRadius (normProfile Q)|)
          (Real.exp (-cε * s))) ∧
    -- spectral
    ∃ lam₀ > (0 : ℝ), ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      PlaneLocalized (invDisorder lam) {E | 4 - d₀ ≤ |E|}
```

The clauses are (i) with (2.6) [eq:B], (ii) with (2.7) [eq:A], (iii) with (2.8) [eq:outside], and the spectral statement. `Space.BothTail` contains both ratios of (2.5) [eq:counts], each with its own condition on the window: a Borel set of positive measure for the ratio of intensities, an interval of positive length for the conditional mean. The upper tail in (i) has no condition on the side of the torus, as in the paper. Clause (iii) is stated for every Q that satisfies the equation of the ground state, and contains the existence of one; Q is unique, `groundState_unique` (`Gs/Uniqueness.lean`). Relation: equivalent.

### 2.2 Theorem 2 [th:law]

```lean
def LawTarget : Prop :=
  ∃ (ρ : ℝ → ℝ) (P : ℝ → ProbabilityMeasure (Set.Ioi (0 : ℝ))), IsEdgeDensity ρ ∧ Continuous P ∧
    (∀ v : ℝ, ∀ V : Set (Set.Ioi (0 : ℝ)), IsOpen V → V.Nonempty →
      0 < (P v : Measure (Set.Ioi (0 : ℝ))) V) ∧
    (∃ b₀ η L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ X : Space, L₀ ≤ X.sizeL lam → ∀ I, MeasurableSet I → 0 < volume I →
      I ⊆ Set.Icc (-(b₀ * Real.log (X.sizeL lam))) (b₀ * Real.log (X.sizeL lam)) →
      ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
        X.Meas (invDisorder lam) (branchSet sg lam I) (fun _ r => ENNReal.ofReal (φ (lam * r))) ∧
        0 < X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ∧
        |X.markedMean (invDisorder lam) (branchSet sg lam I) (fun r => φ (lam * r)) /
            (X.total (invDisorder lam) (branchSet sg lam I) fun _ => 1).toReal -
          (∫ v in I, ρ v * ∫ x, φ x ∂(P v : Measure (Set.Ioi (0 : ℝ)))) / ∫ v in I, ρ v| ≤
          X.sizeL lam ^ (-η)) ∧
    (∃ b₀ η L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ (l : ℕ) [NeZero l], L₀ ≤ min lam⁻¹ (l * lam) → ∀ I : Set ℝ, I.OrdConnected →
      0 < volume I → volume I ≤ 2 →
      I ⊆ Set.Icc (-(b₀ * Real.log (min lam⁻¹ (l * lam)))) (b₀ * Real.log (min lam⁻¹ (l * lam))) →
      ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ 1) → LipschitzWith 1 φ →
        |condMean l (invDisorder lam) (branchSet sg lam I) (fun r => φ (lam * r)) -
          (∫ v in I, ρ v * ∫ x, φ x ∂(P v : Measure (Set.Ioi (0 : ℝ)))) / ∫ v in I, ρ v| ≤
          (min lam⁻¹ (l * lam)) ^ (-η)) ∧
    ((∃ Q, IsGroundState Q) ∧ ∀ Q, IsGroundState Q → ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun s : ℝ => ∫ x, f (Real.sqrt s * x) ∂(P (-s) : Measure (Set.Ioi (0 : ℝ)))) atTop
        (𝓝 (f (squareRadius (normProfile Q))))) ∧
    ∃ c C v₀ : ℝ, 0 < c ∧ c < C ∧ ∀ v : ℝ, v₀ ≤ v →
      1 - Real.exp (-c * v) ≤ ((P v : Measure (Set.Ioi (0 : ℝ)))
        {x | Real.exp (c * v) ≤ x ∧ (x : ℝ) ≤ Real.exp (C * v)}).toReal
```

The clauses are the full support of P_v, (2.9) [eq:C] in intensity, (2.9) for the conditional sample mean on intervals of length at most two, the limit at the outer end, and the bound on the inner side. `Continuous P` is weak continuity. The test φ is a function on the whole line with |φ| ≤ 1 and Lipschitz constant 1; a function on [0, ∞) is extended by x ↦ φ(max(x, 0)), so the two forms are equivalent. A sum with a signed test is the difference of the sums of its positive and negative parts. In the conditional clause, the case φ = 1 shows that a state exists with positive probability. Relation: equivalent.

### 2.3 Theorem 3 [th:density]

```lean
def DensityTarget : Prop :=
  ∃ ρ : ℝ → ℝ, IsEdgeDensity ρ ∧ StrictMono ρ ∧ AnalyticOnNhd ℝ ρ Set.univ ∧
    (∀ sg, IsEdgeSign sg → ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun lam : ℝ => ENNReal.ofReal (invDisorder lam) *
        Space.plane.total (invDisorder lam) Set.univ
          fun E => ENNReal.ofReal (f (invDisorder lam * (shiftedEdge lam - sg * E))))
        (𝓝[>] 0) (𝓝 (∫⁻ v, ENNReal.ofReal (f v * ρ v)))) ∧
    (fun v => ρ v - (1 / (4 * Real.pi) - (1 / (4 * Real.pi)) ^ 2 / v)) =o[atTop] (fun v => v⁻¹) ∧
    (∃ b₀ η C L₀ : ℝ, 0 < b₀ ∧ 0 < η ∧ 0 < C ∧ 1 < L₀ ∧ ∀ lam : ℝ, 0 < lam → ∀ sg, IsEdgeSign sg →
      ∀ X : Space, L₀ ≤ X.sizeL lam →
      let S := Set.Icc (-(b₀ * Real.log (X.sizeL lam))) (b₀ * Real.log (X.sizeL lam))
      ∃ ρlam : ℝ → ℝ, ContinuousOn ρlam S ∧
        (∀ I ⊆ S, MeasurableSet I → X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) =
          ENNReal.ofReal (lam ^ 2) * ∫⁻ v in I, ENNReal.ofReal (ρlam v)) ∧
        ∀ v ∈ S, |ρlam v - ρ v| ≤ C * X.sizeL lam ^ (-η) * ρ v) ∧
    Tendsto (fun s : ℝ => s⁻¹ * Real.log (ρ (-s))) atTop (𝓝 (-2 / gnConst))
```

The function ρ is described by `IsEdgeDensity`: ρ(v) = a P(Z − Y ≤ v), with Z and Y as in (2.10) [eq:D]. There is exactly one such function, `edgeDensity_unique` (`Profile/Main.lean`). Vague convergence is tested on nonnegative continuous functions of compact support. In (2.11) [eq:E] the function `ρlam` is a continuous density of the scaled intensity on the strip, and it gives the intensity of every Borel subset, so it is the continuous version of the physical density. The sentence of the paper on the correction in (2.10) for 1 ≪ v = o(log L) follows from the two displayed clauses and is not repeated. Relation: equivalent.

### 2.4 Corollary 4 [th:edge]

```lean
def EdgeTarget : Prop :=
  ∃ d₀ B cm Cp c₁ M₀ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ 0 < B ∧ 0 < cm ∧ cm < Cp ∧ 0 < c₁ ∧ 1 < M₀ ∧
    ∀ M : ℝ, M₀ ≤ M →
      (∀ E : ℝ, 0 ≤ 4 - |E| → 4 - |E| ≤ d₀ → ∀ J : Set ℝ, J.OrdConnected → 0 < volume J →
        J ⊆ Set.Icc (E - 1 / M) (E + 1 / M) ∩ {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ d₀} →
        ∀ X : Space,
          (X.SideGE (Real.exp (B * edgeScale M E)) →
            X.BothTail M J (fun _ r => (r : ℝ) < Real.exp (cm * edgeScale M E))
              (Real.exp (-c₁ * edgeScale M E))) ∧
          (X.SideGE (min (Real.exp (B * edgeScale M E)) (5 * Real.sqrt M)) →
            X.BothTail M J (fun _ r => Real.exp (Cp * edgeScale M E) < r)
              (Real.exp (-Real.exp (c₁ * edgeScale M E))))) ∧
      ∀ᵐ ω ∂planeLaw, PurePointOn {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ d₀} (planeKernel M ω) ∧
        SimpleOn M ω {v | 0 ≤ 4 - |v| ∧ 4 - |v| ≤ d₀}
```

The two side conditions of the upper tail, l ≥ e^{BK} and l ≥ 5√M, are written as one condition with their minimum. Relation: equivalent.

### 2.5 Corollary 5 [cor:band]

```lean
def BandTarget : Prop :=
  ∃ b B c C M₀ : ℝ, 0 < b ∧ 0 < B ∧ 0 < c ∧ c < C ∧ 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    (∀ E ∈ Set.Icc (-4 : ℝ) 4, ∀ X : Space, X.SideGE (Real.exp (B * bandScale M E)) →
      X.BothTail M (bandWindow M E) (fun _ r => (r : ℝ) < Real.exp (c * bandScale M E))
        (C * Real.exp (-b * bandScale M E)) ∧
      X.BothTail M (bandWindow M E) (fun _ r => Real.exp (C * bandScale M E) < r)
        (C * Real.exp (-Real.exp (b * bandScale M E)))) ∧
    ∀ᵐ ω ∂planeLaw, PurePointOn (Set.Icc (-4) 4) (planeKernel M ω)
```

Relation: same.

### 2.6 Theorem 6 [main:rare]

```lean
def RareTarget : Prop :=
  (∃ Q, IsGroundState Q) ∧ ∀ Q, IsGroundState Q → ∀ ε > (0 : ℝ),
    ∃ cε > (0 : ℝ), ∃ h₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∃ s₀ S : ℝ, 0 < s₀ ∧ ∀ lam s : ℝ, 0 < lam → s₀ ≤ s → lam * Real.sqrt s ≤ h₀ →
    ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
    (∀ E ∈ J, |sg * E - (shiftedEdge lam + lam ^ 2 * s)| ≤ δ * (lam ^ 2 * s)) →
    ∀ X : Space, X.SideGE (S / (lam * Real.sqrt s)) →
      ENNReal.ofReal (Real.exp (-(2 / gnConst + ε) * s)) * volume J ≤
        X.total (invDisorder lam) J (fun _ => 1) ∧
      X.total (invDisorder lam) J (fun _ => 1) ≤
        ENNReal.ofReal (Real.exp (-(2 / gnConst - ε) * s)) * volume J ∧
      X.IntensityTail (invDisorder lam) J
        (fun _ r => ε < |lam * Real.sqrt s * r - squareRadius (normProfile Q)|)
        (Real.exp (-cε * s)) ∧
      X.FarBound (invDisorder lam) J sg (NearProfile (lam * Real.sqrt s) ε (normProfile Q))
        (Real.exp (-cε * s))
```

The three conclusions are the rate (2.16) [main:rate], the radius (2.17) [main:rad] and the profile. The rate is written as two inequalities with a tolerance ε. The windows are all Borel sets of positive measure in a fixed neighbourhood of d/h² = 1, which is the last sentence of the printed theorem. Relation: equivalent.

### 2.7 Theorem 7 [main:lattice]

```lean
def LatticeTarget : Prop :=
  (∀ δ > (0 : ℝ), (∀ ε > (0 : ℝ), ∃ cε > (0 : ℝ), ∃ δ' > (0 : ℝ), ∃ lam₀ > (0 : ℝ),
      ∃ S : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
      (∀ E ∈ J, |sg * E - (4 + δ)| ≤ δ') → ∀ X : Space, X.SideGE S →
        ENNReal.ofReal (Real.exp (-(latticeRate δ + ε) / lam ^ 2)) * volume J ≤
          X.total (invDisorder lam) J (fun _ => 1) ∧
        X.total (invDisorder lam) J (fun _ => 1) ≤
          ENNReal.ofReal (Real.exp (-(latticeRate δ - ε) / lam ^ 2)) * volume J ∧
        X.FarBound (invDisorder lam) J sg (NearMinimizer δ ε) (Real.exp (-cε / lam ^ 2))) ∧
    ∃ R c δ' lam₀ S : ℝ, 0 < c ∧ 0 < δ' ∧ 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
      (∀ E ∈ J, |sg * E - (4 + δ)| ≤ δ') → ∀ X : Space, X.SideGE S →
        X.IntensityTail (invDisorder lam) J (fun _ r => R < r) (Real.exp (-c / lam ^ 2))) ∧
  (∃ v₀ lam₀ c : ℝ, 0 < v₀ ∧ 0 < lam₀ ∧ 0 < c ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ V : ℝ, v₀ ≤ V → ∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J → 0 < volume J →
    (∀ E ∈ J, V ≤ sg * E) → ∀ X : Space, X.SideGE 500 →
      X.IntensityTail (invDisorder lam) J (fun _ r => 0 < r)
        (Real.exp (-c * V ^ 2 / lam ^ 2))) ∧
  ∃ lam₀ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ v₀ : ℝ, ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg →
    ∀ J : Set ℝ, MeasurableSet J → (∀ E ∈ J, v₀ ≤ sg * E) → ∀ X : Space, X.SideGE 500 →
      ∫⁻ E in J, ENNReal.ofReal (Real.exp (-(1 + ε) * E ^ 2 / (2 * lam ^ 2))) ≤
        X.total (invDisorder lam) J (fun _ => 1) ∧
      X.total (invDisorder lam) J (fun _ => 1) ≤
        ∫⁻ E in J, ENNReal.ofReal (Real.exp (-(1 - ε) * E ^ 2 / (2 * lam ^ 2)))
```

"The typical radius is exactly zero" is the explicit bound e^{−cV²/λ²} on the ratio of the states with positive radius, for all energies beyond V, as in (7.2) [high:rad]. The asymptotics of the density "almost everywhere" is a two-sided inequality of measures on Borel sets. Relation: stronger, because the second clause has a rate.

### 2.8 Theorem 8 [main:decay]

```lean
def DecayTarget : Prop :=
  ∃ s₀ : ℝ → ℝ,
    (∀ τ₀ > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < s₀ τ₀ ∧ ∀ lam s : ℝ, 0 < lam → s₀ τ₀ ≤ s →
      lam * Real.sqrt s ≤ 1 →
      (∀ E : ℝ, τ₀ * (lam ^ 2 * s) ≤ |E| - shiftedEdge lam → ∀ (l : ℕ) [NeZero l] (x y : Site l),
        (∀ᵐ ω ∂noiseLaw l, IsUnit (pencil (invDisorder lam) E ω).det) ∧
        Integrable (greenHalf (invDisorder lam) E x y) (noiseLaw l) ∧
        ∫ ω, greenHalf (invDisorder lam) E x y ω ∂noiseLaw l ≤
          C * (Real.sqrt lam)⁻¹ * Real.exp (-c * (lam * Real.sqrt s) * torusDist x y)) ∧
      (∀ sg, IsEdgeSign sg → ∀ J : Set ℝ, MeasurableSet J →
        (∀ E ∈ J, τ₀ * (lam ^ 2 * s) ≤ sg * E - shiftedEdge lam) →
        (∀ (l : ℕ) [NeZero l], 500 * ⌈1 / (lam * Real.sqrt s)⌉₊ ≤ l → ∀ x y : Site l,
          ∫⁻ ω, torusSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
            (torusBlock ψ x (10 * ⌈1 / (lam * Real.sqrt s)⌉₊) *
              torusBlock ψ y (10 * ⌈1 / (lam * Real.sqrt s)⌉₊))) ω ∂noiseLaw l ≤
            ENNReal.ofReal (C * (1 + s) ^ C * ⌈1 / (lam * Real.sqrt s)⌉₊ ^ 2 *
              Real.exp (-c * torusDist x y / ⌈1 / (lam * Real.sqrt s)⌉₊)) * volume J) ∧
        ∀ x y : Plane,
          ∫⁻ ω, planeSum (invDisorder lam) J (fun _ ψ => ENNReal.ofReal
            (planeBlock ψ x (10 * ⌈1 / (lam * Real.sqrt s)⌉₊) *
              planeBlock ψ y (10 * ⌈1 / (lam * Real.sqrt s)⌉₊))) ω ∂planeLaw ≤
            ENNReal.ofReal (C * (1 + s) ^ C * ⌈1 / (lam * Real.sqrt s)⌉₊ ^ 2 *
              Real.exp (-c * planeDist x y / ⌈1 / (lam * Real.sqrt s)⌉₊)) * volume J) ∧
      PlaneLocalized (invDisorder lam) {E | τ₀ * (lam ^ 2 * s) ≤ |E| - shiftedEdge lam}) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ lam : ℝ, 0 < lam → lam ^ 2 * s₀ 1 ≤ 1 → ∀ J : Set ℝ,
      MeasurableSet J → (∀ E ∈ J, s₀ 1 * lam ^ 2 ≤ |E| - shiftedEdge lam) →
      (∀ (l : ℕ) [NeZero l] (x y : Site l),
        ∫⁻ ω, torusOrbit (invDisorder lam) J x y ω ∂noiseLaw l ≤
          ∫⁻ ω, torusVar (invDisorder lam) J x y ω ∂noiseLaw l ∧
        ∫⁻ ω, torusVar (invDisorder lam) J x y ω ∂noiseLaw l ≤ ENNReal.ofReal (C / lam) *
          ∫⁻ E in J, ENNReal.ofReal (Real.exp
            (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * torusDist x y))) ∧
      ∀ x y : Plane,
        ∫⁻ ω, ⨆ t : ℝ, evolutionEntry (planeKernel (invDisorder lam) ω) J x y t ∂planeLaw ≤
          ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation J ∂planeLaw ∧
        ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation J ∂planeLaw ≤
          ENNReal.ofReal (C / lam) * ∫⁻ E in J, ENNReal.ofReal (Real.exp
            (-c * min 1 (Real.sqrt (|E| - shiftedEdge lam)) * planeDist x y))
```

The first clause contains that H − E is almost surely invertible and that the moment is integrable. The block estimate (4.2) [fmm:corr] is stated on one sign of the energy at a time; a set on both sides costs a factor two. In (2.18) [main:variation] the supremum over t is inside the expectation. Relation: equivalent.

### 2.9 Corollary 9 [cor:global]

```lean
def GlobalTarget : Prop :=
  ∃ c C lam₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    (∀ (l : ℕ) [NeZero l] (x y : Site l),
      ∫⁻ ω, torusVar (invDisorder lam) Set.univ x y ω ∂noiseLaw l ≤ ENNReal.ofReal
        (C * Real.exp (-c * Real.exp (-C * invDisorder lam) * torusDist x y))) ∧
    (∀ x y : Plane,
      ∫⁻ ω, (planeKernel (invDisorder lam) ω y x).variation Set.univ ∂planeLaw ≤ ENNReal.ofReal
        (C * Real.exp (-c * Real.exp (-C * invDisorder lam) * planeDist x y))) ∧
    PlaneLocalized (invDisorder lam) Set.univ ∧
    ∀ᵐ ω ∂planeLaw, ∀ V : Set ℝ, IsOpen V → V.Nonempty →
      ∃ x, (planeKernel (invDisorder lam) ω x x).variation V ≠ 0
```

"The spectrum is ℝ" is the statement that every nonempty open set of energies has positive mass for the spectral measure at some site. Relation: equivalent.

### 2.10 Theorem 31 [tube:thm]

```lean
def TubeTarget : Prop :=
  ∃ u₀ ds c C lam₀ : ℝ, 1 < u₀ ∧ 0 < ds ∧ 0 < c ∧ 0 < C ∧ 0 < lam₀ ∧
    (∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc u₀ (edgeShift lam),
      MeasurableSet I → ∀ X : Space, (∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam)) →
      ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal (Real.exp (-C * u ^ (3 / 5 : ℝ))) ≤
        X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ∧
      X.total (invDisorder lam) (branchSet sg lam I) (fun _ => 1) ≤ ENNReal.ofReal (lam ^ 2) *
        ∫⁻ u in I, ENNReal.ofReal (C * u ^ (1 / 4 : ℝ) * Real.sqrt (Real.log u)) ∧
      ∀ n : ℕ, 1 ≤ lam * n → (∀ u ∈ I, lam * n ≤ ds * Real.sqrt u / Real.log u ^ 2) →
        X.intensity (invDisorder lam) (branchSet sg lam I) (Space.ind fun _ r => r ≤ c * n) ≤
          ENNReal.ofReal (lam ^ 2) * ∫⁻ u in I, ENNReal.ofReal
            (C * Real.exp (-c * u ^ (3 / 4 : ℝ) / Real.sqrt (lam * n)))) ∧
    ∀ Q > (0 : ℝ), ∃ dQ u₁ lam₁ : ℝ, 0 < dQ ∧ 1 < u₁ ∧ 0 < lam₁ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₁ →
      ∀ sg, IsEdgeSign sg → ∀ I ⊆ Set.Icc u₁ (edgeShift lam), MeasurableSet I →
      ∀ X : Space, (∀ u ∈ I, X.SideGE (4 * Real.sqrt u / lam)) →
        X.intensity (invDisorder lam) (branchSet sg lam I)
            (Space.ind fun e r => (r : ℝ) ≤ dQ / lam * scaledEnergy lam e ^ (3 / 10 : ℝ)) ≤
          X.total (invDisorder lam) (branchSet sg lam I) fun e =>
            ENNReal.ofReal (Real.exp (-Q * scaledEnergy lam e ^ (3 / 5 : ℝ)))
```

The inequalities (73.1) [tube:dos], (73.2) [tube:tail] and (73.3) [tube:relative] between densities are inequalities between measures on every Borel set of scaled energies in [u₀, c_λ], which is the condition |E| ≥ 4, u ≥ u₀. In the last clause the radius is compared with the energy of each state. Relation: equivalent.

### 2.11 Theorem 33 [pow:main] and Corollary 35 [flow:main]

```lean
def WidthTarget : Prop :=
  ∀ B > (0 : ℝ), ∃ CB > (0 : ℝ),
    (∃ a₁ a₂ s₀ : ℝ, 0 < a₁ ∧ 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
      J.OrdConnected → 0 < volume J →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        ENNReal.ofReal (a₁ * lam ^ 2) * volume J ≤
          X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) ∧
        X.total (invDisorder lam) (freeWindow sg lam δ J) (fun _ => 1) ≤
          ENNReal.ofReal (a₂ * lam ^ 2) * volume J) ∧
    ∀ ε > (0 : ℝ), ∃ K κ s₀ : ℝ, 0 < κ ∧ 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ J ⊆ Set.Icc (-B) B,
      J.OrdConnected → 0 < volume J →
      CB * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
      (∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        (K * widthGamma (edgeShift lam - δ / lam ^ 2) ^ (1 / 4 : ℝ) ≤ (volume J).toReal →
          |(X.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1).toReal /
            (lam ^ 2 * (volume J).toReal) - 1 / (4 * Real.pi)| ≤ ε) ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ κ * (Real.sqrt (edgeShift lam - δ / lam ^ 2) / lam) *
            ((volume J).toReal / widthGamma (edgeShift lam - δ / lam ^ 2)) ^ (1 / 6 : ℝ) →
          X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
            ENNReal.ofReal (ε * lam ^ 2) * volume J) ∧
      ∀ (l : ℕ) [NeZero l], lam ^ (-3 : ℤ) ≤ (l : ℝ) →
        ∫⁻ ω, ENNReal.ofReal ((normCount l lam (volume J).toReal (freeWindow sg lam δ J) ω -
          ∫ ω', normCount l lam (volume J).toReal (freeWindow sg lam δ J) ω' ∂noiseLaw l) ^ 2)
          ∂noiseLaw l ≤ ENNReal.ofReal ε
```

The first part is (74.1) [pow:count]. The second part contains the limit 1/(4π), (74.4) [flow:radius], and the convergence of the centred count in L². The condition w/γ^{1/4} → ∞ of the limit is the inequality with the constant `K`; the proof does not need it (`width_limit` (`Cumul/Main.lean`)). The condition R = o(ℓ(w/γ)^{1/6}) is the inequality with the constant `κ`, chosen after ε. One constant C_B serves both results. Relation: equivalent.

### 2.12 Theorem 34 [up:thm]

```lean
def CoreTarget : Prop :=
  ∀ J : Set ℝ, J.OrdConnected → Bornology.IsBounded J → 0 < volume J →
    (∀ ε > (0 : ℝ), ∃ s₀ : ℝ, ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg →
      (∀ (l : ℕ) [NeZero l], lam ^ (-3 : ℤ) ≤ (l : ℝ) → ∫⁻ ω, ENNReal.ofReal
        ((normCount l lam 1 (freeWindow sg lam δ J) ω - (volume J).toReal / (4 * Real.pi)) ^ 2)
          ∂noiseLaw l ≤ ENNReal.ofReal ε) ∧
      |(Space.plane.total (invDisorder lam) (freeWindow sg lam δ J) fun _ => 1).toReal / lam ^ 2 -
        (volume J).toReal / (4 * Real.pi)| ≤ ε) ∧
    ∃ CJ s₀ : ℝ, 0 < CJ ∧ 1 < s₀ ∧ ∀ lam δ : ℝ, 0 < lam → lam < 1 → 0 ≤ δ →
      s₀ ≤ edgeShift lam - δ / lam ^ 2 → ∀ sg, IsEdgeSign sg → ∀ R : ℝ, 1 ≤ R →
      ∀ X : Space, X.SideGE (lam ^ (-3 : ℤ)) →
        X.intensity (invDisorder lam) (freeWindow sg lam δ J) (Space.ind fun _ r => r ≤ R) ≤
          ENNReal.ofReal (CJ * lam ^ 2 *
            (lam * R / Real.sqrt (edgeShift lam - δ / lam ^ 2)) ^ (2 / 3 : ℝ))
```

Two points are stronger than in the paper. The smallness of λ in (74.3) [up:radius] does not depend on R. On the plane the paper bounds the sum over a measurable, translation-covariant orthonormal family of eigenfunctions. The Lean statement takes, at each eigenvalue, the supremum over all unit eigenvectors. The eigenvalues are almost surely simple for small λ, by Corollary 9 [cor:global], so the bound holds for every orthonormal family of eigenfunctions, with no condition of measurability or covariance.

### 2.13 Proposition 37 [up:dense]

```lean
def DenseTarget : Prop :=
  ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ A₀ : ℝ, A ≤ A₀ → ∃ lam₀ > (0 : ℝ),
    (∀ lam δ : ℝ, 0 < lam → lam ≤ lam₀ → 0 ≤ δ → ∀ sg, IsEdgeSign sg → ∀ (l : ℕ) [NeZero l],
      lam ^ (-3 : ℤ) ≤ (l : ℝ) →
      ∫⁻ ω, ENNReal.ofReal (∑ x : Site l, rowMoment 2 (invDisorder lam) (sg * (4 + δ))
        (A₀ * lam ^ 2) ω x) ∂noiseLaw l ≤
          ENNReal.ofReal (C * Real.log (invDisorder lam) * (l : ℝ) ^ 2) ∧
      ∀ (ω : Site l → ℝ) (x : Site l), rowMoment 4 (invDisorder lam) (sg * (4 + δ))
        (A₀ * lam ^ 2) ω x ≤ C * (A₀ * lam ^ 2) ^ (-6 : ℤ)) ∧
    ∀ D > (0 : ℝ), ∃ CD : ℝ, ∀ lam δ : ℝ, 0 < lam → lam ≤ lam₀ → 0 ≤ δ → ∀ sg, IsEdgeSign sg →
      ∀ (l : ℕ) [NeZero l], 2 * invDisorder lam ^ 10 ≤ (l : ℝ) → ∀ a : Site l,
        ∫⁻ ω, ENNReal.ofReal ((∑ x ∈ sqBox a ⌈invDisorder lam ^ 10⌉₊,
            rowMoment 2 (invDisorder lam) (sg * (4 + δ)) (A₀ * lam ^ 2) ω x) /
              (⌈invDisorder lam ^ 10⌉₊ : ℝ) ^ 2 - C * Real.log (invDisorder lam)) ∂noiseLaw l ≤
          ENNReal.ofReal (CD * invDisorder lam ^ (-D))
```

The matrix S = 1 + 2iηG is `scatter`, the energy d_x is `rowMoment 2`, and the fourth moment is bounded for every sample. The constant C is absolute: it is chosen before A₀ in every clause, where the paper says this only for the last one. Relation: stronger in this point, otherwise the same.

## 3. The definitions behind the main statements

All of these are in `MainDefs.lean`. The Lean text has a comment with the place in the paper for each of them.

| paper object | Lean name | file | relation |
|---|---|---|---|
| §2 [sec:results], the lattice and the torus; max distance d_∞ | `Plane`, `Site`, `planeDist`, `cyclicDist`, `torusDist`, `Space`, `Space.SideGE` | `MainDefs.lean` | same |
| (2.1) [eq:shift], M, c_λ, B_λ, u_E | `invDisorder`, `edgeShift`, `shiftedEdge`, `scaledEnergy` | `MainDefs.lean` | same |
| (2.2) [eq:model], adjacency, potential, H | `hopping`, `noiseLaw`, `planeLaw`, `hamiltonian`, `planeApply` | `MainDefs.lean` | same; on the plane H acts by the pointwise formula |
| H − E and the integrand of the fractional moment | `pencil`, `greenHalf` | `MainDefs.lean` | same |
| eigenvectors of the plane operator, spectral measures μ_yx, time evolution | `IsPlaneEigen`, `IsUnitVec`, `IsResolventColumn`, `IsSpectralKernel`, `planeKernel`, `evolutionEntry` | `MainDefs.lean` | equivalent; the measures are characterized by the resolvent |
| pure point spectrum, simple eigenvalues, exponential decay | `PurePointOn`, `SimpleOn`, `DecayOn`, `PlaneLocalized` | `MainDefs.lean` | equivalent; pure point: every diagonal spectral measure is the sum of its atoms |
| (2.3) [eq:radius], the radius r(ψ) | `halfMassWithin`, `planeHalfMassWithin`, `torusRadius`, `planeRadius` | `MainDefs.lean` | equivalent; the least natural number that passes the test |
| (2.4) [eq:intensity], ν_F and ν | `TorusState`, `PlaneState`, `torusSum`, `planeSum`, `Space.ind`, `Space.intensity`, `Space.total`, `Space.Meas` | `MainDefs.lean` | equivalent for conditions on the energy and the radius; ν on the plane is the full spectral measure at the origin |
| (2.5) [eq:counts], both ratios | `Space.IntensityTail`, `Space.CondTail`, `Space.BothTail` | `MainDefs.lean` | equivalent; a bound of a ratio is written as a product, with the positivity of the denominator |
| ν_φ for a test φ, the conditional sample mean, the length L of Theorem 2 [th:law] | `Space.markedMean`, `condMean`, `Space.sizeL` | `MainDefs.lean` | same |
| the sets J_±(I) and the two edges | `branchEnergy`, `branchSet`, `IsEdgeSign` | `MainDefs.lean` | same |
| K_E, u_E in terms of M; h_b; (2.14) [eq:fullscale] | `edgeScale`, `edgeU`, `height`, `bandScale`, `bandWindow` | `MainDefs.lean` | same; the window (2.12) [eq:inward] is written out in `EdgeTarget` |
| the ground state Q, q = Q/‖Q‖₂, r_□, κ_GN, §§2.2–2.3 | `dd`, `IsGroundState`, `normProfile`, `squareRadius`, `gnConst` | `MainDefs.lean` | equivalent; κ_GN is a supremum over real smooth functions of compact support, Q any positive radial decaying C² solution |
| step interpolation, local lifts, removal of the alternating sign, closeness to q | `stepFun`, `stagger`, `torusLift`, `planeLift`, `NearProfile`, `Space.FarBound` | `MainDefs.lean` | same |
| I₁(δ) and its minimizers, Theorem 7 [main:lattice] | `latticeDirichlet`, `latticeAction`, `latticeRate`, `NearMinimizer` | `MainDefs.lean` | same |
| the walk, its bridge and Y_T, §9 [density] | `unitStep`, `WalkSample`, `walkLaw`, `walkPos`, `bridgeIntegral`, `bridgeLaw` | `MainDefs.lean` | same; the walk is given by a Poisson number of jumps, uniform times and uniform steps |
| the laws of Y and Z, the function ρ of (2.10) [eq:D] | `IsBridgeLimit`, `IsShiftLaw`, `IsEdgeDensity` | `MainDefs.lean` | same |
| spectral sums on a torus in (2.18) [main:variation], block norms in (4.2) [fmm:corr] | `simpleFrame`, `atomEntry`, `torusVar`, `torusOrbit`, `torusBlock`, `planeBlock` | `MainDefs.lean` | same |
| γ, the window ±(4 + δ + λ²J), the normalized count, §74 [pow:sec] | `widthGamma`, `freeWindow`, `normCount` | `MainDefs.lean` | same |
| chord coordinates, S, d_x, the square B, §75.2 [up:kinetic] | `chord`, `scatter`, `rowMoment`, `sqBox` | `MainDefs.lean` | same |

## 4. The table of results and formulas

The numbered results are listed with every displayed formula that a Lean theorem states by itself and that is used elsewhere. The formulas inside the main statements, (2.6)–(2.18), are in Section 2. The word *general* in the last column means that the Lean statement has more parameters than the printed one and contains it.

### 4.1 §3 [ext:2], the local form at the exterior scale

| paper | Lean name | file | relation |
|---|---|---|---|
| (3.1) [gauge:units] | `formLen`, `kinetic`, `localForm` | `Form/Weight.lean` | definition |
| Proposition 10 [gauge:form], (3.2) [gauge:close] | `localForm_close` | `Form/LocalForm.lean` | same, on squares of the plane; an embedded square of a torus has the same law |
| Proposition 10 [gauge:form], (3.3) [gauge:moment-form] and the upper bound after it | `formWeight`; `localForm_weight`; `formWeight_isClosed` | `Form/Weight.lean`; `Form/LocalForm.lean`; `Form/Weight.lean` | stronger: W is the least admissible weight, which is attained and measurable |
| (3.4) [gauge:counter] | `gridCounter`; `gridCounter_log` | `Form/Grid.lean`; `Form/Counter.lean` | stronger: for every N ≥ 1; the sum over frequencies is the definition of c_N, and c_N = E Q_x is in Section 7 |
| (3.5) [gauge:offset] | `gridCounter_offset` | `Form/Counter.lean` | stronger: for every λ > 0 and s ≥ 1 with 1 ≤ hN ≤ K |
| (3.6) [gauge:identity] | `gauge_identity` | `Form/Identity.lean` | same; a version with two functions and any mass is (8.3) |
| (3.7) [gauge:taylor] | `gridRem_le` | `Form/Identity.lean` | stronger: constants one, and the seminorm in place of the norm |
| Lemma 11 [gauge:fields], (3.8) [gauge:tails] | `gridField_holder_le`, `gridQuad_sobolev_le` | `Form/Fields.lean` | split; the factor σ is taken out |
| (3.9) [gauge:wick] | `gridMult_sq_hat_le` | `Form/Fields.lean` | general: every multiplier bounded by A⟨k⟩⁻¹, and every L^p |
| Lemma 12 [gauge:product], (3.10) [gauge:dual] | `sobSq_mul_le` | `Form/Sobolev.lean` | general: two functions and a complex Hölder multiplier; it is also (8.10) |
| (3.11) [gauge:distance] | `gaussDist_tail_le` | `Form/Gauss.lean` | general: every set of measure at least 1/2 and every r ≥ 0 |

### 4.2 §4 [ext:3], fractional moments

| paper | Lean name | file | relation |
|---|---|---|---|
| (D1) in §4.1 [ext:3.1] | `dirGap_prob` | `Cuts/Inputs.lean` | proved with g = τ₀/4 for every subset of a ball; weaker in one point: tori of side at least b₀L (Section 5) |
| (D2) in §4.1 [ext:3.1] | `dirWeight_moment` | `Cuts/Inputs.lean` | stronger: all moments, linear in the distance of the energy below the shifted edge |
| Proposition 13 [fmm:prop], (4.1) [fmm:block] | `block_decay` | `Cuts/BlockDecay.lean` | stronger: every exponent p ≤ 1/16, and a second bound without a power of s at large distance |
| Proposition 13 [fmm:prop], (4.2) [fmm:corr] | `corr_torus`; `corr_plane` | `Decay/Corr.lean`; `Decay/PlaneSpec.lean` | stronger: every Borel set of energies with d ≥ τ₀h², also unbounded; split into tori and plane |
| Proposition 13 [fmm:prop], (4.3) [fmm:site] | `site_half` | `Decay/Site.lean` | same, on every torus, with almost sure invertibility and integrability |
| (4.4) [fmm:trace] | `localTrace_le` | `Schur/Trace.lean` | general: the matrix S is only required to have the rows of the local operator inside |
| (4.5) [fmm:ims] | `localization_identity` | `Schur/Trace.lean` | general: every self-adjoint matrix and real cutoff |
| (4.6) [fmm:two] | `shift_moment_two` | `Schur/ShiftMoment.lean` | general: standard deviations up to any fixed σ₀ |
| (4.7) [fmm:one] | `shift_moment_one`, `shift_moment_lower` | `Schur/ShiftMoment.lean` | split; general as (4.6); the lower bound for every p > 0 |
| (4.8) [fmm:middle] | `middle_moment` | `Cuts/Apriori.lean` | stronger: before the square root, and in the Hilbert–Schmidt norm |
| (4.9) [fmm:cuts] | `cut_first`, `cut_two` | `Cuts/Commutator.lean` | general: any inner matrix with the right rows; it is also (10.7) |
| (4.10) [fmm:bilinear] | `cut_bilinear` | `Cuts/Commutator.lean` | general: a source on one side, every real energy |
| (4.11) [fmm:pieces] | `cut_piece` | `Cuts/Commutator.lean` | general: every energy and potential |
| (4.12) [fmm:recursion] | `cut_recursion` | `Cuts/Recursion.lean` | general: any inner operator; it is also (10.8) |
| (4.13) [fmm:local] | `local_mass_le` | `Decay/Local.lean` | general: every radius ρ ≥ L, and energies below the shifted edge |
| (4.14) [fmm:root] | `root_density_le` | `Decay/Local.lean` | equivalent: integrated over J and averaged over t′ |
| (4.15) [fmm:short] | `block_short_long`, `block_short_short` | `Decay/Short.lean` | split by the side of the torus |
| §4.6 [ext:3.6], from sites to the variation | `torusVar_le_green` | `Decay/Energy.lean` | stronger: every Borel set, every torus |
| (2.18) [main:variation] | `torusOrbit_le`, `torusVar_le`; `planeOrbit_le`, `planeVar_le` | `Decay/Energy.lean`; `Decay/Theorem.lean` | split; the first inequality for every sample |

### 4.3 §5 [ext:4], arbitrarily narrow windows

| paper | Lean name | file | relation |
|---|---|---|---|
| (5.1) [pt:schur] | `window_schur_mass`, `window_schur` | `Window/Schur.lean` | the first is the printed formula; the second is general: shifts along a positive profile and any mark of the state |
| (5.2) [pt:marked] | `marked_le` | `Window/Marked.lean` | stronger: every s ≥ 1, every radius ρ ≥ L, every Borel set of energies |
| (5.3) [pt:action] | `meshAction`, `meshRate`; `latticeRate`; `cAction` | `Action/Lattice.lean`; `MainDefs.lean`; `Gs/ClassH.lean` | definition; at h = 0 the value 2τ/κ_GN is the definition, and `action_ge`, `action_near` show that it is the infimum |
| the last equality of (5.3) [pt:action] | `action_ge`; `action_near` | `Gs/Sharp.lean`; `Gs/Quartic.lean` | equivalent |
| Lemma 14 [pt:compact], continuity | `meshRate_continuousOn` | `Action/Zero.lean` | same |
| Lemma 14 [pt:compact], compactness | `lemma14_pos`, `lemma14_mesh`; `lemma14_zero` | `Action/Zero.lean`; `Gs/Lemma14.lean` | split: h_n → h_* > 0; h_n → 0; the continuum, where convergence is in H¹ (stronger) |
| Euler equation after Lemma 14 [pt:compact] | `lattice_euler`; `optimizer_regular` | `Action/Compact.lean`; `Gs/Euler.lean` | on the lattice same; in the continuum weaker (Section 5) |
| (5.4) [pt:lower] | `packet_lower`; `space_density` | `Rare/Lower.lean`; `Plane/Packet.lean` | equivalent: tori first, then every space |
| (5.5) [pt:res] | `root_near` | `Rare/Root.lean` | equivalent for small errors: residual at most one, ζ ≤ 1/4 (Section 5) |
| (5.6) [pt:charge] | `charge_le`, `packet_gap` | `Rare/Gap.lean` | weaker: the lower bound of the form only (Section 5) |
| (5.7) [pt:upper] | `packet_upper`; `space_density` | `Rare/Upper.lean`; `Plane/Packet.lean` | equivalent: tori first, then every space |
| the single packet, §5.4 [ext:4.4] | `single_packet` | `Rare/Pairs.lean` | stronger: the rate does not depend on β and B |
| (5.8) [pt:shape] | `packet_shape`; `space_shape` | `Rare/Shape.lean`; `Plane/Packet.lean` | equivalent: distance to the set of all minimizers |
| the upper bound of the radius, end of §5.5 [ext:4.5] | `packet_radius`; `space_radius` | `Rare/Shape.lean`; `Plane/Packet.lean` | same, for windows of positive measure |
| (5.9) [pt:localdos] | `local_density`; `space_local_density` | `Window/Density.lean`; `Plane/Small.lean` | same; `density_le` (`Window/Density.lean`) and `exterior_density_ge` (`Window/Density.lean`) contain the case of every s ≥ 1 |
| (5.10) [pt:smallcores] | `small_cores_le`; `space_small_cores` | `Window/Small.lean`; `Plane/Small.lean` | same; the constant depends on m only |
| (5.11) [pt:compactdos] | see Section 7 | — | proved; no main theorem depends on it |
| (5.12) [pt:marked-density] | `marked_density_le` | `Window/Marked.lean` | equivalent: integrated over every Borel set of energies |

### 4.4 §§6 [ext:5] and 7 [ext:6], infinite volume and very high energies

| paper | Lean name | file | relation |
|---|---|---|---|
| (6.1) [plane:transport] | `plane_transport` | `Plane/Transport.lean` | equivalent: multiplied by the number of sites of the tile |
| convergence of the intensities, §6.1 [ext:5.1] | `total_tendsto`, `total_ge_of_tori`, `total_le_of_tori` | `Plane/Total.lean` | stronger: every bounded continuous test |
| transfer of a marked estimate, §6.1 [ext:5.1] | `local_mark_le`; `whole_mark_le`, `plane_radius_le` | `Plane/Transfer.lean`; `Plane/States.lean` | split: local marks, marks of the whole state, large radii |
| the optimizers of the sharp inequality, §6.2 [ext:5.2] | `groundState_exists`; `groundState_unique`; `groundState_profile`, `optimizer_orbit` | `Gs/Classification.lean`; `Gs/Uniqueness.lean`; `Gs/Classification.lean` | same; proved in the library |
| continuity and strict increase of the mass function of q, §6.2 [ext:5.2] | `halfMass`, `radius_window` | `Gs/Stability.lean` | same |
| the subrange s₀ ≤ d/λ² ≤ T, §6.3 [ext:5.3] | see Section 7 | — | proved; no main theorem depends on it |
| (6.2) [plane:fraction] | see Section 7 | — | proved; no main theorem depends on it |
| (7.1) [high:den] | `high_lower`; `high_upper`; `space_high_density` | `High/Lower.lean`; `High/Site.lean`; `High/Space.lean` | equivalent: an inequality of measures; the lower bound already for v ≥ 25 |
| (7.2) [high:rad] | `high_radius`; `space_high_radius` | `High/Pairs.lean`; `High/Space.lean` | same |
| the last two clauses of Theorem 7 [main:lattice] | `high_zero_radius`, `high_density` | `High/Space.lean` | same as in Section 2.7 |

### 4.5 §8 [proxy], the comparison of two meshes

| paper | Lean name | file | relation |
|---|---|---|---|
| (8.1) [disp:proxy:1] | `IsMeshPair`; `meshPair_side_le` | `Mesh/Cells.lean`; `Mesh/Offset.lean` | equivalent: the last inequality is a consequence of the other conditions |
| (8.2) [disp:proxy:2] | `MeshClose`, `mesh_compare` | `Mesh/Compare.lean` | equivalent: white noise is a finite family of Gaussians on common pieces (Section 6.4); no lower bound on n; the event contains the invertibility |
| h′ ≤ R^{−A} after (8.2) [disp:proxy:2], and the moment of the difference | `mesh_compare_power`, `mesh_compare_moment` | `Mesh/Derived.lean` | same |
| (8.3) [disp:proxy:3] | `meshForm_eq` | `Mesh/Gauge.lean` | stronger: every mesh and every real u |
| (8.4) [disp:proxy:4] | `meshOffset_eq`, `meshOffset_sub_le` | `Mesh/Offset.lean` | same, with the consequence for two meshes |
| (8.5) [disp:proxy:5] | `meshP_moment` | `Mesh/Moments.lean` | equivalent: P is an explicit function of the sample |
| (8.6) [disp:proxy:6] | `massKernel_sq_le` | `Mesh/Kernel.lean` | stronger: the rate does not depend on the lower bound of Nh |
| (8.7) [disp:proxy:7] | `meshZ_hat_le`; `gridMult_mul_hat_le` | `Mesh/Moments.lean`; `Mesh/Folding.lean` | stronger: in every L^p; the first inequality for two linear fields |
| (8.8) [disp:proxy:8] | `massField_gap_le`, `meshZ_gap_le`, `meshZ_cut_le` | `Mesh/LowField.lean` | split by lines; the first two in every L^p |
| (8.9) [disp:proxy:9] | `meshForm_gap_le`, `gaugeTest_gap_le` | `Mesh/FormGap.lean` | split; for every sample, with a polynomial in P |
| (8.10) [disp:proxy:10] | `sobSq_mul_le` | `Form/Sobolev.lean` | same |
| (8.11) [disp:proxy:11] | `mesh_inverse_moment`, `mesh_block_moment` | `Mesh/Inverse.lean` | stronger: the power of 1 + |u| is q |
| (8.12) [disp:proxy:12] | `meshForm_abs_le`, `meshForm_lower`, `meshK_count_le` | `Mesh/Count.lean` | split; for every sample |
| (8.13) [disp:proxy:13] | `meshSol_high_le` | `Mesh/HighFreq.lean` | same, for every cutoff m ≥ 1 |

### 4.6 §9 [density], the density profile

| paper | Lean name | file | relation |
|---|---|---|---|
| (9.1) [disp:density:1] | `edgeDensity_vague`, `edgeDensity_cumulative`, `edgeDensity_unique` | `Profile/Main.lean` | stronger: both edges, also for the cumulative measure, and ρ is unique |
| (9.2) [disp:density:2] and the shape of ρ | `edgeDensity_shape` | `Profile/Main.lean` | same: strictly increasing from 0 to a, real analytic, with the expansion |
| (9.3) [disp:density:3] | `edge_tail` | `Heat/Trace.lean` | same: on tori of scaled side at least r₀ and on the plane |
| (9.4) [disp:density:4] | `heatTrace_plane`; `heatTrace_torus`, `heatTrace_torus_sign` | `Walk/Plane.lean`; `Walk/Torus.lean` | split: plane, torus at the upper edge, torus at both edges with the sign of the winding; every t > 0 |
| the exit probability and the limit Z_*(t), §9.2 [ss:density:2] | `walk_exit_le`; `heatTrace_limit` | `Walk/Exit.lean`; `Walk/Removal.lean` | same |
| (9.5) [disp:density:5] | `heatTrace_bridge`; `bridge_exp_tendsto` | `Walk/Bridge.lean` | split: the formula, for every t > 0; the limit as T → ∞, at each t > 0 at which the heat trace on the plane is assumed to converge to a finite limit, which `heatTrace_limit` (`Walk/Removal.lean`) proves for small t, the range of the paper |
| the limiting law of Y_T and the law Z, §9.3 [ss:density:3] | `bridgeLimit_exists`, `bridgeLimit_moments`; `shiftLaw_exists` | `Walk/Limit.lean`; `Profile/Shift.lean` | same |
| p_T(0) = a/T + O(T⁻²), §9.3 [ss:density:3] | `walkProb_zero` | `Walk/Kernel.lean` | same |
| (2.11) [eq:E] | `density_physical` | `Scaling/Main.lean` | same; it needs the two last periodic tests |
| the outer rate of ρ, last clause of Theorem 3 [th:density] | `edgeDensity_outer` | `Scaling/Outer.lean` | same |

### 4.7 §10 [two-cuts], the periodic criterion

| paper | Lean name | file | relation |
|---|---|---|---|
| (10.1) [disp:two-cuts:1] | `PeriodTest`, `periodTest_of_hs` | `Period/Test.lean` | definition, with the operator norm; the printed form with the Hilbert–Schmidt norm implies it |
| κ of §10.1 [ss:two-cuts:1] | `periodRatio` | `Period/Contract.lean` | definition |
| (10.2) [disp:two-cuts:2] | `block_transmission`; `blockRate_common` | `Period/Contract.lean`; `Period/Corr.lean` | same, at both edges; the second is the bound at every distance with a common bound of the periods |
| (10.3) [disp:two-cuts:3] and the spectral statement | `common_pairs`; `plane_pairLe`, `plane_localized` | `Period/Common.lean`; `Period/Plane.lean` | general: the period may depend on u; the printed form is in Section 7 |
| (10.4) [disp:two-cuts:4], first line | `period_density` | `Period/Criterion.lean` | same, on tori of side at least r₀/λ (Section 5) |
| (10.4) [disp:two-cuts:4], second line | `radius_tail`; `window_outputs` | `Period/Radius.lean`; `Join/Window.lean` | general: from any exponential bound of the pairs; the printed form is in Section 7 |
| (10.5) [disp:two-cuts:5] | `outer_comparison` | `Cuts/Apriori.lean` | equivalent: squared |
| (10.6) [disp:two-cuts:6] | `block_apriori` | `Cuts/Apriori.lean` | general: every s ≥ 1; the case s = 1 is the printed one |
| (10.7) [disp:two-cuts:7] | `cut_two`; `innerK_eq_torusK` | `Cuts/Commutator.lean`; `Period/Inner.lean` | split: the identity, and the rows of the inner operator |
| (10.8) [disp:two-cuts:8] | `cut_recursion`; `weight_factor_le`, `inner_factor_le` | `Cuts/Recursion.lean`; `Period/Test.lean` | split: the recursion and its two factors |
| the contraction, end of §10.3 [ss:two-cuts:3] | `period_contraction` | `Period/Contract.lean` | same |

### 4.8 §72 [assembly], the proof of the main results

Some theorems of this table are steps of the assembly and have premises, which are hypotheses of their signatures. The relation in the last column holds under these premises. All of them are proved in the library, and the theorems of Section 1.1 have none.

| premise | content | proved by | theorems that assume it |
|---|---|---|---|
| `LowerStmt` (`Assembly/Endpoints.lean`) | Proposition 15 [pr:lower] | `lower_holds` (`Assembly/Main.lean`) | `scales_edge` |
| `UpperStmt` (`Assembly/Endpoints.lean`) | Proposition 16 [pr:upper] | `upper_stmt` (`Assembly/MarkedDecay.lean`) | `scales_edge`, `scales_localized` |
| `LastTest`, `GrowTest` (`Join/Premise.lean`) | the two last periodic tests, §65.5 [ss:last-scale:5] and §66.3 [ss:growing:3] | `lastTest` (`Final/Last.lean`), `growTest` (`Final/Grow.lean`) | `scales_edge`, `scales_second`, `scales_localized`, `scales_intensity`, `law_intensity`, `condLaw_of`; also `density_physical` of Section 4.6 and `limitLaw_ends` of Section 6.6 |
| `CommonUpperStmt` (`Join/Strip.lean`) | §67 [unified-test] on the inward strip | `commonUpper_of` (`Join/Strip.lean`), from `UpperStmt` and `GrowTest` | `var_strip`, `var_univ` |
| `BoundedUpperStmt` (`Join/Bounded.lean`) | §67 [unified-test] at bounded energies | `boundedUpper_of` (`Join/Bounded.lean`), from `LastTest` | `var_bounded`, `var_univ` |

The theorems `rare_scales`, `var_bulk` and `var_outer` have no such premise.

| paper | Lean name | file | relation |
|---|---|---|---|
| Theorem 1 [th:scales] (i), (ii), (iii), spectral part | `scales_edge`, `scales_second`, `scales_localized`; `rare_scales` | `Public/Scales.lean`; `Plane/Rare.lean` | split, under the premises above except for (iii); order of the names: (i), (ii), spectral, (iii) |
| Theorem 1 [th:scales] (ii), ratio of intensities | `scales_intensity` | `Scaling/Intensity.lean` | same, under the two periodic tests |
| (2.9) [eq:C], intensity and conditional mean | `law_intensity`; `condLaw_of` | `Invert/Main.lean`; `Public/Radius.lean` | split, under the two periodic tests |
| Corollary 9 [cor:global], the regions of energy | `var_bulk`; `var_strip`, `var_bounded`; `var_outer`; `var_univ` | `Global/Outer.lean`; `Global/Strip.lean`; `Global/Outer.lean`; `Global/Main.lean` | split: central interval, inward strip, bounded strip, outside, whole axis; the second, third and fifth under the premises above |
| Corollary 9 [cor:global], the support | `ae_support_univ` | `Count/Support.lean` | stronger: every M > 0 |
| comparison of K_E and u_E, and of h_b on I(E), proofs of Corollaries 4 [th:edge] and 5 [cor:band] | `edgeU_le_edgeScale`, `edgeScale_le_edgeU`, `height_comparable` | `Scale.lean` | stronger: every M ≥ 1 |

### 4.9 §73 [tube:sec], windows between the two edges

| paper | Lean name | file | relation |
|---|---|---|---|
| (73.1) [tube:dos] | `tube_lower`; `tube_upper` | `Tube/Lower.lean`; `Tube/Upper.lean` | split; for every λ > 0 with u₀ ≤ c_λ |
| (73.2) [tube:tail] | `tube_tail` | `Tube/Tail.lean` | same |
| (73.3) [tube:relative] | `tube_relative` | `Tube/Main.lean` | same |
| (73.4) [tube:completion] | `tube_completion` | `Tube/Elim.lean` | same |
| Lemma 32 [tube:elim], the variable B | `tubeB_tail`, `tubeB_shift` | `Tube/Forms.lean` | same; B is an explicit function of the potential |
| Lemma 32 [tube:elim], (73.5) [tube:coercive] | `tube_coercive` | `Tube/Elim.lean` | same, with α = 3/4 |
| Lemma 32 [tube:elim], (73.6) [tube:pair] | `tube_pair` | `Tube/Elim.lean` | same; one extension Gz serves all t and f |
| (73.7) [tube:comm] | `tube_comm`, `tube_comm_rough` | `Tube/Cutoff.lean` | weaker: only the cutoff scale m = 1 (Section 5) |
| (73.8) [tube:low] | `tube_low` | `Tube/Interior.lean` | weaker: only m = 1 (Section 5) |
| (73.9) [tube:matrix] | `tube_matrix` | `Tube/Moment.lean` | weaker in one point: only a₀ = k; stronger: failure probability 1/k |
| (73.10) [tube:schur] | `window_schur`, `window_root_ge`; `tube_overlap_le` | `Window/Schur.lean`; `Tube/Upper.lean` | the first is the formula, general: with a positive weight, as in §73.3 [tube:level], and any mark of the state; the second is the lower bound from one root, used for the lower density; the third is the mean squared overlap with a fixed vector, used for the upper density |
| the wave packet and its root, §73.3 [tube:level] | `tube_packet`; `tube_correction`, `tubeGood_prob`; `tube_root_near` | `Tube/Packet.lean`; `Tube/Correct.lean`; `Tube/Root.lean` | split |
| (73.11) [tube:four] | `tube_four` | `Tube/Four.lean` | equivalent: raised to the fourth power |
| (73.12) [tube:prob] | `tubeBad_prob`, `tubeBad_shift` | `Tube/Event.lean` | same |
| (73.13) [tube:project] and the spreading of the mass | `tube_project`, `tube_spread`, `tube_core` | `Tube/Project.lean` | same, for functions that solve the equation on one square |
| (73.14) [tube:bad] | `tube_bad_torus`, `tube_bad_plane` | `Tube/Marked.lean` | equivalent: the mass on one ball or square of side n |
| the packets of §73.6 [tube:packets] | `tube_arcs`, `tube_ring_tests` | `Tube/Arcs.lean` | split |

### 4.10 §74 [pow:sec], counts and very small radii

| paper | Lean name | file | relation |
|---|---|---|---|
| (74.1) [pow:count] and the limit 1/(4π), Theorem 33 [pow:main] | `width_count`, `width_limit` | `Cumul/Main.lean` | stronger: every constant C_B > 0, and no condition w/γ^{1/4} → ∞ |
| the centred count in L², Theorem 33 [pow:main] | `width_variance` | `Cumul/Main.lean` | same |
| (74.2) [eq:cumulative] | `cumulative_close` | `Cumul/Close.lean` | same, as two one-sided inequalities for s ≤ c_λ; the rate does not depend on B |
| change of period, change of mesh | `period_change`; `mesh_change`; `cumulative_sandwich` | `Cumul/Period.lean`; `Cumul/Mesh.lean`; `Cumul/Close.lean` | split |
| Theorem 34 [up:thm], the count | `core_count` | `Cumul/Main.lean` | same |
| (74.3) [up:radius] | `coreRadius_of_smallRadius`; `window_small_radius`; `window_small_cores` | `Radius/Main.lean`; `Radius/Window.lean`; `Radius/Main.lean` | the first is the statement with (68.8) [disp:lower:7] as a hypothesis, which `smallRadiusBound` (`Public/Main.lean`) proves; the others are its two ranges of radii: `window_small_radius` also has the first bound of (68.8) as a hypothesis, with fixed constants (`SmallRadiusAt` (`Radius/Window.lean`)), and `window_small_cores` has no such hypothesis |
| (74.4) [flow:radius] | `widthRadius_of_smallRadius` | `Radius/Main.lean` | as the previous row |

### 4.11 §75 [dense], moments at the scattering width

| paper | Lean name | file | relation |
|---|---|---|---|
| Lemma 36 [up:basic], the three bounds | `dense_basic` | `Dense/Basic.lean` | same, for both signs of the energy; C does not depend on p₀ |
| Lemma 36 [up:basic], last sentence | see Section 7 | — | proved; no main theorem depends on it |
| (75.1) [up:eq1] | `dense_diff_moment` | `Dense/Moments.lean` | stronger: every real energy, every η > 0 |
| (75.2) [up:eq2] | `dense_fourth_moment` | `Dense/Moments.lean` | stronger: every real energy, every η > 0 |
| (75.3) [up:eq3] | `gauss_centered_le` | `Dense/Gauss.lean` | stronger: continuously differentiable functions, constant π/2 |
| (75.4) [up:eq4] | `dense_ibp`, `dense_mean_eq` | `Dense/Mean.lean` | same, with the invertibility that defines R |
| (75.5) [up:eq5] | `dense_mean_sub` | `Dense/Mean.lean` | same |
| the commutator, the energy and the moments of a row, §75.2 [up:kinetic] | `chord_commutator`; `dense_energy`, `dense_site_mean`; `rowMoment_le` | `Dense/Chord.lean`; `Dense/Kinetic.lean`; `Dense/Decay.lean` | stronger: for every sample, except the mean, which is stated at each site |
| the exponential bound of the resolvent, §75.2 [up:kinetic] | `dense_decay` | `Dense/Decay.lean` | general: every self-adjoint matrix with nearest-neighbour entries at most those of A |

## 5. Where a Lean statement is weaker in form than the print

None of the thirteen main statements is weaker than the printed one. The differences below concern intermediate statements. In each case the later proofs were carried out with the weaker form.

### 5.1 Added hypothesis

| place | hypothesis in Lean | why it suffices |
|---|---|---|
| (D1), §4.1 [ext:3.1], `dirGap_prob` (`Cuts/Inputs.lean`) | the torus has side at least b₀L, with b₀ depending on τ₀ | the paper fills the missing sites with additional samples; (4.1) [fmm:block] and (4.3) [fmm:site], which use (D1), are proved on all tori of the printed range |
| (5.5) [pt:res], `root_near` (`Rare/Root.lean`), and the base field, `base_event_prob` (`Rare/Root.lean`) | the residual is at most one and ζ ≤ 1/4; the base event has probability at least 1/2, where the paper has a probability tending to one | the lower bound of the density uses small errors and a fixed positive probability |
| the radius after (5.8) [pt:shape], `packet_radius` (`Rare/Shape.lean`) | the window has positive measure | the ratio is only defined then |
| (10.4) [disp:two-cuts:4], first line, `period_density` (`Period/Criterion.lean`) | tori of side at least r₀/λ | (5.9) [pt:localdos] is stated for lh above a fixed constant, and the periods in use are larger |
| the profile clause of Theorem 6 [main:rare] | the auxiliary statement on marks far from a profile asks that the condition is Borel and invariant under a constant phase | closeness to q has both properties |

The hypotheses are satisfied where the statements are used, so they do not appear in a main statement.

### 5.2 Narrower range or special case

| place | range in Lean | why it suffices |
|---|---|---|
| (2.4) [eq:intensity], `Space.intensity` (`MainDefs.lean`) | conditions on the energy and the radius only | the shape of a state enters through `Space.FarBound`; no other condition occurs in the paper |
| H¹ ⊂ L⁶ and the Euler equation, §5.2 [ext:4.2], `optimizer_regular` (`Gs/Euler.lean`) | real functions; the Euler equation for real nonnegative optimizers at h_* = 0, τ_* = 1, with C² regularity | a complex optimizer is a constant phase times a translate of a real one, and other τ_* follow by dilation |
| §§5.3–5.5, (5.4), (5.7), (5.8) | tori of side at least S/h | the plane is obtained in §6 [ext:5], `space_density` (`Plane/Packet.lean`), `space_shape` (`Plane/Packet.lean`) |
| the comparison of counts in §6.1 [ext:5.1], `total_le_of_tori` (`Plane/Total.lean`) | bounds of the form w(E) dE | (5.9) and (7.1) have this form |
| the plane side of a marked estimate, §6.1 [ext:5.1], `plane_radius_le` (`Plane/States.lean`) | the sum over eigenvectors | the spectrum is pure point where the estimate is used, and the total intensity is treated by `total_le_of_tori` (`Plane/Total.lean`) |
| (73.7) [tube:comm], (73.8) [tube:low], `tube_comm` (`Tube/Cutoff.lean`), `tube_low` (`Tube/Interior.lean`) | the cutoff scale m = 1 | §73 uses no other scale |
| (73.9) [tube:matrix], `tube_matrix` (`Tube/Moment.lean`) | a₀ = k | the proof of Theorem 31 [tube:thm] does not use a₀ = k^{3/2} |
| μ ≍ k² in §73.1 [tube:fourier] | b ≤ √u/log² u | this is the range of (73.2) [tube:tail] |

The restrictions are those of the use, so the main statements have the range of the paper.

### 5.3 Weaker conclusion

| place | conclusion in Lean | why it suffices |
|---|---|---|
| the passage to the plane in §4.5 [ext:3.5] | the left side of (4.2) [fmm:corr] is at most the variation of the block measure; the paper has equality | (4.2) is an upper bound |
| the lower density before (12.1) [eq:S5], `exterior_density_ge` (`Window/Density.lean`) | integrated against any weight of the potential outside the ball: for almost every exterior, not for every one | it is only used after integration over the exterior |

### 5.4 One half, or a clause left out

| place | what is stated | why it suffices |
|---|---|---|
| (5.6) [pt:charge], `charge_le` (`Rare/Gap.lean`) | the lower bound of the form; the paper bounds the absolute value of the change | the gap of the operator needs the lower bound only |
| the energy of a cut solution before (73.7) [tube:comm], `tube_cut_energy` (`Tube/Cutoff.lean`) | the upper bound; the paper has an identity with an error | the bound in H^{3/4} needs the upper bound only |
| the wave packet of §73.3 [tube:level], `tube_packet` (`Tube/Packet.lean`) | a bound in H¹ and a tail in H²; the paper has all H^j | the following steps use these bounds only |
| the two lower bounds after (5.8) [pt:shape] | not stated (Section 6.7) | no main statement uses them |

No statement of this part has a weaker order of the constants than the print.

### 5.5 Formal differences, by section

These do not change the content of a statement and are not listed one by one. In every section many intermediate lemmas are proved for more parameters than the paper needs: every side, energy, exponent or sample in place of a restricted range, with explicit constants in place of O(1).

- **§2.** Thresholds for "small λ" and for sequences; ratios as products; measurability and finiteness inside the statement; the density inequalities as inequalities of measures.
- **§3 [ext:2].** The increments of the fields use the max distance divided by N; explicit constants; intermediate estimates for every N ≥ 1.
- **§4 [ext:3].** The factor κ of the operator may be any number between h⁻² and L²; explicit cosine cutoffs in the partition of unity; almost sure invertibility as a separate clause.
- **§§5–7.** Neighbourhoods of a limit point (h_*, τ_*) for sequences; H¹ as the closure of the test functions in the graph norm; Borel sets for densities; h² is contained in the length of the physical window.
- **§8 [proxy].** The random constant P is a function of the sample, and the deterministic bounds are powers of R(1 + |u|)P; the comparison is stated in the forms that later sections use.
- **§9 [density].** The formulas hold for every t > 0 and with values in [0, ∞]; a path that touches the distance l/4 counts as an exit.
- **§10 [two-cuts].** One test at the upper edge gives both edges and all parities; tests with a moment q ≥ p are allowed.
- **§73 [tube:sec].** N is a power of two near k^A with N⁸ ≤ n³; the rectangle of the packet has width 2nb^{−4/3}; the cutoffs are fixed smooth functions; polynomial factors are explicit.
- **§§74, 75.** Explicit size conditions, true for large s, in the change of period and mesh; explicit constants in the Hilbert–Schmidt and exponential bounds.

## 6. Where the proof takes another route

### 6.1 §4 [ext:3] and §5 [ext:4]

- **The weak bound in §4.3 [ext:3.3].** For nonnegative residues the measure of the level set of a sum of poles is computed exactly (`poles_volume_eq` (`Schur/WeakBound.lean`)), in place of a decomposition into dyadic intervals.
- **Averages in place of tilings.** In §§5.4–5.6, 6.3 and 10.5 the paper covers the torus by disjoint tiles. The Lean proofs average over all balls of one radius and use translation invariance.
- **Lemma 14 [pt:compact] for h > 0.** The identity I_h(τ) = h⁻² I₁(h²τ) (`meshRate_scale` (`Action/Lattice.lean`)) reduces every positive mesh to the unit lattice (`lattice_compact` (`Action/Compact.lean`), `lattice_exists` (`Action/Compact.lean`)). The interpolation step is an explicit L⁴ bound on unit squares, where the paper uses L⁶.
- **One statement for two roots.** The calculations that give an eigenvalue of the Schur complement near zero in §5.3 [ext:4.3] and in the lower density of §5.6 [ext:4.6] are one lower bound, `window_root_ge` (`Window/Schur.lean`), applied twice.

### 6.2 §6 [ext:5]

- **From tori to the plane.** The estimates on whole eigenfunctions on the plane, (5.8), the radius and the profile, are limits of the estimates on tori of growing side, by lower semicontinuity of the marks and the tightness that (4.2) [fmm:corr] gives (`whole_mark_le` (`Plane/States.lean`), `plane_radius_le` (`Plane/States.lean`)). The paper repeats the sum over packets on the plane. A window can cut the lift of a torus state, so the profile on the plane with tolerance γ is taken from the tori with the smaller tolerance γ²/192.
- **The optimizers of the sharp inequality.** The paper cites the classification and the uniqueness of the ground state. The library proves both. An optimizer is made symmetric by reflections, with a polarization argument (`memH_polarize` (`Gs/ClassHSymm.lean`)), and is regular by the positive kernel of (1 − Δ)⁻¹ (`yuk_pos` (`Gs/Heat.lean`), `optimizer_regular` (`Gs/Euler.lean`)). The radial equation has at most one positive decaying solution (`radial_unique` (`Gs/Uniqueness.lean`)), by a functional that is monotone along two solutions.
- **Squares that wrap around the torus.** In the comparison of the radius with r_□, a ball on the torus is cut into pieces in the lift, of which at most one meets the bulk of the profile. The paper argues that a wrapping square misses the central region.

### 6.3 §7 [ext:6]

- **The lower bound of (7.1) [high:den].** The probability of the event on nine sites is bounded below by that of a small cube inside it, one coordinate at a time (`nine_prob` (`High/Lower.lean`)), in place of an integral of an eight-dimensional density over a ball.

### 6.4 §8 [proxy] and §9 [density]

- **White noise.** The paper couples the two meshes by continuous white noise on the unit square. In Lean the square is cut into finitely many pieces that refine the cells of both meshes, with one standard Gaussian variable for each piece. The two fields are linear functions of this family, and the norms of (8.2) are norms of matrices indexed by the pieces. This is the same coupling.
- **The thermodynamic limit in §9.1 [ss:density:1].** It is taken along the periods ⌊R/h⌋ + 1, first for tests of compact support.
- **Strict monotonicity of ρ.** It follows from analyticity and the two different limits, and does not use that Z has a positive density.

### 6.5 §10 [two-cuts]

- **The inner square** is centred at x, and the two cutoffs are linear ramps of ⌈1/λ⌉ sites. The paper uses smooth products and a centre that is rounded.

### 6.6 §72 [assembly]

- **Theorem 1 [th:scales] (ii).** The paper takes the lower quantile of the radius from (5.11) [pt:compactdos] and the upper one from §67 [unified-test]. In Lean both come from the limiting intensity of §69.5 [ss:limit:5]: it has no mass at radii near zero and near infinity, uniformly for bounded energies (`limitLaw_ends` (`Scaling/Intensity.lean`), `scales_intensity` (`Scaling/Intensity.lean`)).
- **Long windows in (ii).** For the conditional ratio a window in [−U, U] is cut into windows of length at most two, and the fractions are added (`condTail_union` (`Cond/Tail.lean`)). The paper adds the deviations of the counts, §70.3 [ss:conditional:3].
- **The exponent of the upper tail in (i)** is chosen as a sum of the constants of the two inputs; the paper asks for C > 2B.
- **Corollary 9 [cor:global].** Near the edges, (67.1) [eq:commonblock] is used on the whole inward strip (`var_strip` (`Global/Strip.lean`)), in place of (P) [eq:upper] and the inequality of §4.6 [ext:3.6] on [−4, 4]. The bound of every region has the form e^{KM} exp(−e^{−KM}D), and the interpolation weight is 1/(1 + M) in place of 1/(1 + log M) (`min_wideRate_le` (`Global/Scalar.lean`)). The spectral statement follows from one weighted bound of the variation on ℝ, not region by region. The conclusion is the same.
- **The support of the spectrum.** The paper cites the literature. In Lean every open interval has positive intensity at each M > 0 (`Space.total_pos` (`Count/Positive.lean`)), and a translation-invariant event has probability zero or one (`planeLaw_zero_or_one` (`Count/Support.lean`)).
- **Corollary 5 [cor:band] on the plane** compares the two regions through the full spectral measure, and does not use the identity between its mass and the sum over eigenvectors.

### 6.7 §§73–75

- **§73.4 [tube:annulus], §73.6 [tube:packets].** The energies are cut into pieces of length √u/(2b), and the bad event, the cutoff N and the packets are fixed on each piece. The paper argues with open events, semicontinuity and Fatou's lemma. The marked mass is measured on one ball (torus) or one square (plane) of side n, not on a covering by unit squares.
- **§73.2 [tube:aux].** The estimates are proved for functions on the plane that solve the equation inside one square, which contains both the torus and the plane.
- **(73.9) [tube:matrix].** The norm is bounded by a trace of a power with a Gaussian moment bound, which gives the failure probability 1/k.
- **§73.3 [tube:level].** The good event is transferred to the field with its mean removed, in place of moving the mean into the source.
- **§74 [pow:sec].** The period in the change of period has either parity, because the alternating sign is removed inside each square; the paper takes even periods and staggers globally.
- **Corollary 35 [flow:main].** The proof works with C_B = 1 and κ = 1, and does not use the condition w ≥ C_Bγ^{1/4}.
- **Proposition 37 [up:dense], the average over a square.** The row energy is localized by deleting the bonds at the boundary of a square around the site (`cutRow` (`Dense/Decay.lean`), `cutRow_local` (`Dense/Decay.lean`)), and the average is concentrated by bounded differences (`cutRow_concentration` (`Dense/Main.lean`)). The paper extends a Dirichlet resolvent by zero, colours the square and applies Hoeffding's inequality to each colour. The bound of the free resolvent before (75.5) [up:eq5] counts the momenta in energy shells, in place of the density of states and arcs.

### 6.8 Results without a Lean statement

| place | content | what is used instead |
|---|---|---|
| §1 [sec:introduction], §2.7 [scope] | known results from the literature, outline of the proof | nothing depends on them |
| after (5.8) [pt:shape] | the radius is at least c/h, and half of the mass needs at least c/h² sites | not used by a main statement; the profile in Theorem 6 [main:rare] and the radius (2.17) [main:rad] contain the sharp form |
| last subsection of §75 [dense] | an obstruction to closing the dense channels | a remark on the method; no result depends on it |
| (11.4) [eq:S1] (outside this part) | states with radius below a small multiple of √(M/u) have ratio at most e^{−Du}, for arbitrary D | not proved; the lower bounds of the radius in Theorem 1 [th:scales] do not use it |

## 7. Statements proved in the library on which no main theorem depends

| paper | Lean name | file | relation |
|---|---|---|---|
| (3.4) [gauge:counter], c_N = E Q_x | `gridQuad_mean` | `Form/Fields.lean` | same |
| (5.11) [pt:compactdos] | `compact_density`; `space_compact` | `Window/Small.lean`; `Plane/Small.lean` | same, on tori and on every space |
| closeness to the profile for nearly minimal action, §6.2 [ext:5.2] | `stability` | `Gs/Stability.lean` | same |
| the subrange s₀ ≤ d/λ² ≤ T, §6.3 [ext:5.3] | `outer_radius_le`, `outer_tail` | `Plane/Outer.lean` | same, on tori of side at least S/λ with S depending on T and on the tolerance |
| (6.2) [plane:fraction] | `fraction_le` | `Plane/Fraction.lean` | stronger: c = 1/8, and no condition on the intensity |
| (10.3) [disp:two-cuts:3] and the spectral statement | `period_pairs`, `period_localized` | `Period/Criterion.lean` | same |
| (10.4) [disp:two-cuts:4], second line, and the quantile after it | `period_radius`, `period_quantile` | `Period/Criterion.lean` | same; the quantile on tori of side at least r₀/λ |
| Lemma 36 [up:basic], last sentence | `dense_basic_multiple` | `Dense/Basic.lean` | same |

In the proofs of the main theorems their place is taken by `space_local_density` (`Plane/Small.lean`) and `space_small_cores` (`Plane/Small.lean`) for (5.11), by the limiting intensity (Section 6.6) for §6.3, by the deviations of the counts in §70 [conditional] for (6.2), and by `common_pairs` (`Period/Common.lean`) and `window_outputs` (`Join/Window.lean`) for (10.3) and (10.4).

# Part II. The proof of the lower bound, §§11–43

This part covers `inward.tex` from "Two estimates on periodic squares" to "Proof of the linear time proposition". Results are cited by the number and the TeX label of the paper. Lean names are in the namespace `AndersonEdge`, unless the full name begins with `Anderson2D`, the library for bounded energies on which this one depends. A file `X/Y` is `AndersonEdge/X/Y.lean`.

The relation of a Lean statement to the printed one is described by these words.

- *Same*: the printed statement, up to notation.
- *Equivalent*: the same content in another form or normalization, or the printed wording with `o(1)`, "sufficiently large" or "comparable" is replaced by written constants and thresholds.
- *Stronger*: the Lean statement contains the printed one.
- *Split into parts*: the named theorems together give the printed statement.
- *Weaker*, or *see Differences*: something in the wording is given up; the subsection on differences says what, and why it suffices.

Propositions 15 [pr:lower] and 16 [pr:upper] are the two main estimates stated here. Their Lean statements `lower_holds` (`Assembly/Main`) and `upper_stmt` (`Assembly/MarkedDecay`) have no hypotheses. The other results of the range are steps of the proof of Proposition 15 and tools for the later sections. Most of them have hypotheses in their signatures, as in the paper: the data at the start of an interval, the tests up to a stop, or the conclusion of an earlier section.

## Conventions that hold in all of Sections 14 to 43

- *Time is discrete.* The Brownian matrix is replaced by a Gaussian grid with independent increments, truncated at a level that is never reached outside an event of negligible probability. Statements "for all times" are statements at all nodes of the grid. Stochastic integrals are finite sums, and martingale inequalities are used at the nodes. Proposition 15 itself is a statement on the original Gaussian matrix.
- *The clock.* The library runs with variance `1/u` at time `s + X`, where `X = -log(uγ)`. This is (15.4) [eq:dictionary], and it holds exactly at every node. In Sections 17 to 20 the units are `K = u/Y` and `β = Y²γe^{-s}`.
- *Distances.* Balls, cells and moments use the maximum distance on the torus, not the graph distance. The two differ by at most a factor 2. Only the 120th moment of Proposition 15 is stated with the graph distance.
- *Small quantities.* `o(1)`, `o(u)`, `o(T)` and `O_*` are replaced by a fixed number `ε` or `η` and a threshold for `u`, or by a written power of `u`. For some internal statements it is not asserted that the `o(1)` is uniform, because each user fixes the scales first.
- *Failure probabilities* are joint probabilities: the start event and the failure of the conclusion together have small probability. The exponent is free where the paper says "for every fixed".
- *Measurability and integrability* are part of the statements where a probability or an expectation is taken. These clauses are not repeated below.

## The table

### Section 11: Two estimates on periodic squares

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (11.1) [eq:clock], (11.2) [eq:optical] | — | definitions: the clock is written with explicit reals `M`, `u` and `d` in each statement, and the optical equation is the predicate `Anderson2D.Flow.IsPositiveRoot` (`Anderson2D/Flow/Root`) |
| Proposition 15 [pr:lower], (L) [eq:lower] | `lower_holds` (`Assembly/Main`); `LowerStmt`, `LowerGood` (`Assembly/Endpoints`) | equivalent. The signature has no hypothesis; the energy is `E = 4 - d`; `M → ∞` and `d → 0` are thresholds, `e^{o(T)}` is `e^{ηT}` for every `η > 0`, the constant `c_*` may be any number in `(0, c₀]`. The 120th moment uses the graph distance as printed |
| (11.3) [eq:meshbudget] | `Lower.HostParams` (`Lower/Volume`) | same; a field of the record of the parameters of the periodic square |
| Proposition 16 [pr:upper], (P) [eq:upper] | `upper_stmt` (`Assembly/MarkedDecay`); `UpperStmt`, `UpperBound` (`Assembly/Endpoints`) | equivalent. The signature has no hypothesis; both edges, every side, almost sure invertibility and integrability are part of the conclusion. The proof is in the part on §59 |
| (11.4) [eq:S1] | — | no Lean statement; see Other routes |

### Section 12: Local estimates at the wavelength scale

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (12.1) [eq:S5] | `exterior_density_ge` (`Window/Density`) | equivalent up to the shape of the window: a ball of radius `r₀⌈1/h⌉` in place of the square of side `32⌈1/h⌉`, for almost every exterior |
| (12.2) [eq:S7] | — | no separate statement; see Other routes |

### Section 13: Spectral averaging and the normalization of counts

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (13.1) [eq:S8] | `averaging_torus_eq`, `averaging_plane_eq`, `averaging_torus_mean_le`, `averaging_plane_mean_le`, `averaging_plane_not_eigen` (`Count/Averaging`) | stronger: an equality before the density is bounded, with the constant `(2π)^{-1/2}`. Positivity of the counts: `noiseLaw_count_pos`, `Space.total_pos`, `Space.exists_density` |
| (13.2) [eq:S9], (13.3) [eq:S10] | — | no Lean statement; see Other routes |
| (13.4) [eq:S4] | `Anderson2D.Grid.gauss_conc` (`Anderson2D/Grid/GaussConc`) | stronger: the exponent is `t²L²/2`. The theorem is in the library Anderson2D |

### Section 14: The equation for the spatial form

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (14.1) [eq:F20] | `Anderson2D.Flow.RespGuard` (`Anderson2D/Flow/Response`) | a set of premises. In Lean it is the predicate `RespGuard` of Anderson2D, which asks for more than the display; see Differences |
| (14.2) [eq:F21] | `drift_matrix` (`Leg/Noise`); `Anderson2D.Flow.rootField_response'`, `Anderson2D.Flow.logY_response'`, `Anderson2D.Flow.C_response'` (`Anderson2D/Flow/BaseGenerator`) | split into parts: the identity for `B`, and the noise and drift of the root, of `log y` and of the entries of `C`, as statements on the generator |
| (14.3) [eq:F22] | `noise_covariance` (`Leg/Noise`) | stronger: explicit constants |
| (14.4) [eq:F23], (14.5) [eq:F24] | `Anderson2D.Flow.resp_localDrift`, `Anderson2D.Flow.resp_squareDrift`, `Anderson2D.Flow.resp_supNorm` (`Anderson2D/Flow/LocalDrift`) | split into parts, in Anderson2D: (14.4) is a step of the proof, (14.5) is the conclusion on cells, on squares and in the supremum norm; read by `Leg/Rates`, `Leg/Noise` and `Response/FrameF` |

### Section 15: Continuation of the positive solution

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| Proposition 17 [pr:continuation] | `leg_continuation`, `LegGood` (`Leg/Theorem`); `leg_continuation_tests` (`Native/Continue`) | equivalent on the grid, with written ranges for the parameters; one statement for both choices of `p`. The second theorem adds that every node passes the common tests |
| (15.1) [eq:F35] | `LegGood.high` (`Leg/Theorem`) | same, as a field of the conclusion |
| (15.2) [eq:labels] | `onNative_cmp` (`Native/Interval`); `labels_id` (`Leg/Labels`) | equivalent; also in the case of labels `p ≤ 1 + log L²` is required |
| (15.3) [eq:F36] | `leg_entries` (`Leg/Entries`) | equivalent |
| (15.4) [eq:dictionary] | `clock_stepVar` (`Leg/Clock`); `srcOut_dictionary` (`Sources/Objects`) | same, exact at every node |
| (15.5) [eq:F37] | `Leg.NodeOK` (`Leg/Record`); `leg_no_contact` (`Leg/Theorem`) | equivalent; the list of tests of the stop differs, see Differences |
| (15.6) [eq:F1] | `leg_pair` (`Leg/LogY`) | stronger: between any two nodes |
| (15.7) [eq:analytic-short] | `leg_gap` (`Leg/Gap`) | stronger: the kept gap `q` is any prescribed number in `(q_i, 1)` |
| (15.8) [eq:F4] | `leg_compare`, `leg_accuracy` (`Leg/Compare`) | equivalent; the second theorem gives every prescribed accuracy when `p/u` is small |
| §15.4 [sub:continuation-4], the compactness of `P_s` and the tail bound (no number) | `leg_compact` (`Leg/Spatial`) | the tail bound for a finite list of accuracies, as printed; the compactness at the accuracy `1/24` only, see Differences |

### Section 16: Evolution of a prescribed source space

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| Proposition 18 [pr:sources] | `leg_sources` (`Sources/Interval`) | equivalent on the grid, with a stronger failure probability; two side conditions, see Differences |
| (16.1) [eq:F58] | `outBounds_of_tests` (`Sources/Metric`); `sourceFirst_of_out`, `sourceCoeff_of_out` (`Sources/Objects`) | split into parts: the outputs, the first line, the coefficients |
| (16.2) [eq:F59] | `srcOut_noise`, `srcOut_drift` (`Sources/Commute`) | same |
| (16.3) [eq:F60] | `srcN0_rate`, `srcN_rate` (`Sources/RateN`); `srcF_rate` (`Sources/RateF`); `srcA_rate` (`Sources/RateA`) | split into parts, stronger: errors relative to the sum of the lower orders |

### Section 17: The free solution and the first time interval

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| Proposition 19 [pr:warm] | `edgeLists_holds`, `edgeSets_holds`, `edgeLate_holds` (`Lists/WarmClosed`) | split into parts: the whole statement with (17.2), (17.3) and (20.5); the bounds for sets of tiles; the late bounds. Fixed powers of `u` are smaller than printed |
| (17.1) [eq:W1] | `edgeSets_holds` (`Lists/WarmClosed`); `WarmUnitLine` (`Stage/WarmRun`) | same, as part of the conclusion; the rate in the middle of the interval is a small fixed power |
| (17.2) [eq:W2] | `rankCount_rank` (`Sets/RankCount`); `rankFactor_norm` (`Sets/RankFactor`); `cell_residual` (`Glue/Copies`) | split into parts: rank, norm (`βu^{15}` in place of `βu^{24}`), first norm. Stronger in the norm |
| (17.3) [eq:W3] | `listOut_count`, `ListOut` (`Lists/EdgeLists`); `listStart_gram` (`Lists/ListStart`) | equivalent: a lower bound of the form on a subspace of the stated dimension, from which the count of eigenvalues follows; time zero is the last name |
| (17.4) [eq:W4] | `edgeFree_symbol` (`Warm/FreeSymbol`) | equivalent where it is read; `Y ≤ e^s` is written as a premise of the lower bound of the symbol in `refL_symbol_ge` (`Stage/LocalPoincare`) |
| (17.5) [eq:W5] | — | no separate statement: it is (14.2) in the units of this section |
| (17.6) [eq:W6] | `edge_width`, `edge_mixC`, `edge_mixN`, `edge_absPow` (`Warm/CleanMix`) | split into parts; exponents `.334` and `.445` |
| (17.7) [eq:W7] | `edgeNode_drift` (`Warm/CleanDrift`) | weaker by logarithms, see Differences |
| (17.8) [eq:W8] | `edgeSmooth_prob` (`Warm/CleanSmooth`); `edgeLines_smooth` (`Stage/SmoothLine`) | equivalent form with a smaller fixed power as error, see Differences |
| (17.9) [eq:W9] | `TwRowFourth_nodeDrift` (`Stage/RowFourth`); `edgeLines_row` (`Stage/RowLines`); `fourth_holds` (`Stage/Fourth`) | equivalent in use: other numerical constants, explicit error `1/8` for `o(1)` |

### Section 18: Propagation on the comparison square

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (18.1) [eq:W19] | `rowExp_holds` (`Stage/RowExp`); `passDiag_holds'` (`Stage/PassDiag`) | stronger at the start: every admitted choice of the parameters; exponents of the error smaller |
| (18.2) [eq:W22] | `conjPassive_holds` (`Stage/ConjPassive`); `conjActive_holds` (`Stage/ConjActive`) | stronger: every rate, constants chosen after it |
| (18.3) [eq:W12] | `pairTests_holds` (`Stage/Pair`); `terminal_holds` (`Stage/Terminal`) | stronger: the weight has an extra factor, which is one in the paper's case |
| (18.4) [eq:W17] | `rankCount_compress` (`Sets/RankCount`) | equivalent, for the two bases `u` and `𝔟` |

### Section 19: Preserving lists of probability columns

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (19.1) [eq:G10] | `listDrift_state` (`Lists/ListDrift`) | equivalent, with smaller exponents: the state satisfies either `J ≤ 𝔟^{.0033}` or the display |
| (19.2) [eq:G11] | `listCharge_drop`, `listCharge_del` (`Lists/ListCharge`) | stronger: every orthogonal projection; the cuts are at grid nodes |
| (19.3) [eq:G12] | `listDrift_brackets` (`Lists/ListDrift`) | equivalent: the first and the last member of the display, and the bracket of `H` |

### Section 20: Signed corrections and simultaneous source estimates

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (20.1) [eq:W23] | `listJoin_pair` (`Lists/ListJoin`); `listSphere_join` (`Lists/ListSphere`) | split into parts |
| (20.2) [eq:W24] | `listStep_moments` (`Lists/ListStep`); `listDrift_rates` (`Lists/ListDrift`) | stronger: of the source only `‖Sw‖² ≤ u²‖w‖²` is used |
| (20.3) [eq:L2] | `listSphere_end` (`Lists/ListSphere`) | equivalent; the exponent of the inverse is `2B₀ + 1` |
| (20.4) [eq:L5] | `edge_dir`, `dirStage_fail` (`Lists/DirStage`); `lists_union` (`Lists/EdgeLists`) | split into parts: one source, then the union over the lists |
| (20.5) [eq:L6] | `edgeLists_holds` (`Lists/WarmClosed`); `edgeLists_of_sets` (`Lists/EdgeLists`); `unit_lists` (`Glue/Units`); `listOut_lift` (`Hybrid/ListLift`) | equivalent: a part of the conclusion for a finite family of lists fixed before the run; after the lift the upper bound of the fourth norm is stated |

### Section 21: Propagation from a small square

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| Lemma 20 [lem:annular] | `Annular.annular_event`, `Annular.annular_range` (`Annular/Lemma20`) | stronger: the first theorem has the range `R(1 + log u) ≤ κu`, failure `e^{-cu}` and one gauge for all small second potentials; the second is the printed range `R ≤ C_* u^{.9}` |
| (21.1) [eq:W25] | `Annular.interior_gauge` (`Annular/Interior`) | equivalent |
| (21.2) [eq:W26] | `Annular.source_le`, `Annular.value_le` (`Annular/Propagate`) | stronger: explicit factors `C√R e^{2r}`, `Cu√R e^{3r}` |
| (21.3) [eq:W27] | `Annular.sum_inv_le`, `Annular.sum_pow_le` (`Annular/Weight`); `Annular.tilt_delta`, `Annular.tilt_sobolev` (`Annular/Tilt`) | split into parts; the last bound stops at `1 + log(1/h)` |
| (21.4) [eq:W28] | `Annular.embed_four`, `Annular.embed_dual`, `Annular.embed_potential` (`Annular/Embed`) | split into parts, by interpolation in `L⁴` |
| (21.5) [eq:W29] | `Annular.corrQ_mean`, `Annular.corrMean_log`, `Annular.mean_main` (`Annular/Mean`) | stronger: every mass at least one |
| (21.6) [eq:W30] | `Annular.corr_sup_tail`, `Annular.corr_local_tail` (`Annular/Field`) | stronger: explicit probabilities |
| (21.7) [eq:wickglobal] | `Annular.corrW_hsSq_le` (`Annular/Quadratic`) | stronger: the bound by `C R²/u²`, for every weight with the counting property |
| (21.8) [eq:W31], (21.9) [eq:lintrace] | `Annular.corrV_trace_le` (`Annular/Linear`); `Annular.gaussMat_parts`, `Annular.gaussMat_trace_le` (`Annular/GaussTrace`) | split into parts; (21.8) has no statement of its own, its bound is inserted in the first theorem |
| (21.10) [eq:W32] | `Annular.tilt_event`, `Annular.tilt_inverse` (`Annular/Event`) | split into parts, stronger: the first theorem gives a closed event with one gauge for all small second potentials, a potential `q` of the bond expansion with the local bound (its formula is not stated), and two forms within `ε` of the free ones; the second gives the inverse bound 2 for `ε ≤ 1/2` |
| (21.11) [eq:W33] | `Annular.drift_form`, `Annular.drift_equation` (`Annular/Local`); `Annular.energy_le` (`Annular/Energy`) | split into parts |
| (21.12) [eq:W34] | `Annular.point_test` (`Annular/PointTest`) | equivalent: the bump is the normalized indicator of the box, the test point is arbitrary, and the closeness of the forms to the free ones, which (21.10) [eq:W32] gives, is a premise |
| (21.13) [eq:W35] | `Annular.free_column` (`Annular/Column`) | equivalent; Chebyshev polynomials in place of the root |

### Section 22: Local estimates on the physical lattice

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (A) [eq:gap], (B) [eq:regular] | `StateGood`, `stateGood_leg` (`Common/State`) | same: one record for both displays, with a written error in place of `o(1)` |
| (22.1) [eq:G25] | `restart_point_le` (`Restart/Scale`) | equivalent |
| (22.2) [eq:G28] | `restart_form_box`, `restart_form_tail` (`Restart/LocalForm`); `restart_form_max` (`Restart/FormMax`) | stronger in the shape of the rectangles and in the variances; the supremum over the time interval only for the original field |
| (22.3) [eq:G29] | `restart_potForm` (`Restart/FormSum`); `localGood_grid` (`Restart/FormMax`) | stronger: probability `e^{-q}` for every `q ≥ u` |
| (22.4) [eq:G30] | `restart_modulus` (`Restart/Diagonal`) | stronger: the spectral parameter may depend on the site |
| (22.5) [eq:G32] | `sampling_error` (`Restart/Sampling`) | the first of the two bounds, for all `δ ≤ 1`; the second is not used, see Differences |
| (22.6) [eq:G31] | `pairPath_deriv` (`Restart/Interp`) | stronger: twice differentiable tests with bounded derivatives |
| (22.7) [eq:G40] | `restart_decay`, `restart_decay_native`, `restart_decay_late` (`Restart/Decay`); `restart_markedRoot` (`Restart/Root`); `marked_low` (`Restart/Record`) | stronger: the field need not be a root, and the end time is free |

### Section 23: Returning to the fine lattice

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| Lemma 21 [lem:warm-lift] | `warm_lift`, `warm_direct` (`Lift/WarmLift`); `lift_exact` (`Lift/Exact`); `glue_fromWarm` (`Glue/Out`); `direct_event` (`Lift/Direct`); `lift_low_late`, `lift_high_late` (`Glue/LiftLate`) | split into parts: the passage from a coarser lattice, the exact root with the output, the glued output, and the lattices that need no passage. One event serves every signed correction and every bounded root |
| (23.1) [eq:localdiag] | `LocalDiag`, `lift_localDiag` (`Lift/Residual`) | the display is the predicate `LocalDiag`; the theorem carries it from the coarse to the fine lattice, with the constant `32 C_*` |
| (23.2) [eq:G41] | `lift_relation` (`Lift/Scale`) | same, with the factor `1 - e^{-T}` of the exact clock |
| (23.3) [eq:G42] | `lift_algebra`, `lift_norm`, `lift_layers` (`Lift/Residual`) | split into parts |
| (23.4) [eq:G43] | `lift_compare` (`Lift/Compare`) | stronger: every height up to a power of `u` |
| (23.5) [eq:G44] | `group_compare` (`Lift/Group`); `resid_decay` (`Lift/ResDecay`); `trial_decay` (`Lift/Trial`) | equivalent for the scalars used, see Differences |
| (23.6) [eq:G45] | `momTest_gen` (`Lift/Moment`); `group_moment` (`Lift/Group`) | split into parts: the bound of the generator before the expectation, for every pair of potentials with the local bounds `UnitHeight` (`Restart/Diagonal`) and all `1 ≤ m ≤ 2u`; the integrated bound of the moment of order `2⌈u⌉` of the change of one entry, at the end of the interpolation |
| (23.7) [eq:G46] | `free_compare` (`Lift/FreeOff`) | stronger: every common scalar in `[0, 1]` |
| (23.8) [eq:G47] | `repMat_shift` (`Lift/Repeat`) | same |
| (23.9) [eq:G48] | `quad_form` (`Lift/Quad`) | same |
| (23.10) [eq:G49] | `lift_scalar` (`Lift/Scale`) | same, with the remainder `-c e^{-T}/u` written |
| (23.11) [eq:G50] | `lift_rowMass`, `localDiag_rowMass` (`Lift/RowMass`) | equivalent; for the constant see Corrections of the text |
| (23.12) [eq:G51], (23.13) [eq:G52] | `trial_identity`, `trial_diag` (`Lift/Trial`) | same |
| (23.14) [eq:G53] | `gap_trial` (`Lift/GapLift`); `trial_supInverse`, `lift_root` (`Lift/Exact`) | equivalent; the inverse in the supremum norm is bounded by a fixed power of `u` |
| (23.15) [eq:G54] | `lift_weighted`, `lift_moment` (`Lift/Weighted`) | stronger: also an explicit transfer of every moment |
| (23.16) [eq:G55] | `form_weights`, `lift_form` (`Lift/FormLift`) | split into parts: the comparison of the weights and of the forms |
| (23.17) [eq:G56] | `form_decomp` (`Lift/FormAlg`) | same |
| (23.18) [eq:G57] | `weight_lift` (`Lift/WeightIn`) | equivalent; the diameter of a block is bounded by `u^{31}(1 + log u)` |
| (23.19) [eq:G58] | `weight_error` (`Lift/WeightOut`) | equivalent |

### Section 24: Continuation on the physical lattice

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (24.1) [eq:G59] | `blockSum_mass` (`Native/Pert`) | stronger: for the sum over any set of the signed blocks, with written powers of their common bound `K` |
| (24.2) [eq:G60] | `LegGood.entry` (`Leg/Theorem`); `native_continuation` (`Native/Continue`); `legCap_small` (`Common/Caps`) | split into parts: the bound of the entries is a field of the good event, in the form (15.3) [eq:F36]; the second theorem gives the event on the physical lattice; the third says that the right side is at most `ηs` at the end `s` of an interval |
| (24.3) [eq:G61] | `entranceCap_kernel`, `entranceCap_blocks` (`Native/Entrance`) | equivalent, under weaker premises |
| (24.4) [eq:G34] | `rowCoef_near_one`, `natRow_ratio` (`Native/Compare`) | split into parts: the bound of `a_x - 1`, and the comparison of the rows |
| (24.5) [eq:G36] | `natRow_diff` (`Native/Rows`) | equivalent |
| (24.6) [eq:G62] | `native_sources`, `native_interval` (`Native/Sources`); `native_continuation` (`Native/Continue`) | equivalent; the regularizer is written in the coefficients |

### Section 25: An entrance on a common probability space

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| Proposition 22 [pr:common], (25.1) [eq:G95] | `common_entrance`, `common_average` (`Common/Entrance`); `native_entrance` (`Common/Runs`) | equivalent, for every side from `e^{4T}` to `e^{6T}`. The first and the last theorem have the premise `EdgeListsStmt`, which is Proposition 19 and is proved by `edgeLists_holds`. The second integrates over the real parameter and has the bound for each value as its premise |
| (25.2) [eq:G96] | `glue_charge` (`Glue/Charge`); `glue_run` (`Glue/Assign`) | equivalent, as an upper integral |
| (25.3) [eq:G97] | `comp_rank` (`Common/CompRank`); `tilePt_size` (`Common/Tiles`) | split into parts, for every set of tiles with small active charge: the rank and the sum of the absolute values of the entries; the operator norm |
| (25.4) [eq:G98] | `lists_leg`, `lists_first` (`Common/ListLeg`); `SpanOK` (`Common/Span`) | equivalent: a retained subspace on which the form is bounded below, for the later intervals and for the first one; the count of the eigenvalues follows from it and is not a separate statement |
| (25.5) [eq:G99] | `fail_joint` (`Common/FailJoint`) | equivalent; the guards are those of the end node |
| (25.6) [eq:G100] | `frozen_decay` (`Returns/FrozenDecay`); `return_test_decay` (`Common/TestDecay`) | equivalent |
| (25.7) [eq:G101] | `fail_column` (`Common/FailColumn`); `fail_list` (`Common/HostCharts`); `Annular.physical_list` (`Annular/Lists`) | equivalent: `e^{αt}` with small fixed `α` for `e^{o(t)}` |
| (25.8) [eq:G102] | `diff_outputs` (`Common/DiffEq`); `fail_contain` (`Common/FailJoint`); `range_net` (`Common/RangeNet`) | split into parts: the equation of the difference, the containment of the event, the net |
| (25.9) [eq:G103] | `patch_columns` (`Returns/Scatter`) | equivalent; both norms, with the dependence on the source constants written |
| (25.10) [eq:G104] | `elapsed_patch` (`Returns/PatchBlocks`) | equivalent; one component at a time |
| (25.11) [eq:G105] | `elapsed_segment`, `elapsed_root` (`Returns/ElapsedRoot`); `leg_step` (`Common/Step`) | split into parts, explicit constants; for `Q` inside the segment see Differences. The last theorem states the whole interval |

### Section 26: A trace estimate for two solutions

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| Proposition 23 [pr:chart] | `Chart.pr_chart` (`Chart/Main`); `Chart.ChartMap`, `Chart.ChartComplex`, `Chart.ChartFine` (`Chart/Interface`) | stronger in most points (every start time of the flow, explicit constants, orbits for the whole domain); the field and the additional test are asserted to exist, without their formula |
| Lemma 24 [lem:trace], (26.1) [eq:P1], (26.2) [eq:P2] | `Chart.lem_trace` (`Chart/Trace`); `Chart.SymmSol` (`Chart/Localize`) | same: the square is one period of a torus, and the event is measurable |
| (26.3) [eq:P3], (26.6) [eq:P6] | `Chart.localize` (`Chart/Localize`) | equivalent; the error of the cutoff only in the weighted second norm |
| (26.4) [eq:P4] | `Chart.goodField_prob` (`Chart/Norms`) | stronger: every `u ≥ 1` and `log N ≤ 13u` |
| (26.5) [eq:P5] | `Chart.point_le` (`Chart/Norms`) | equivalent, for finitely supported functions |
| (26.7) [eq:P7] | `Chart.loc_energy` (`Chart/Energy`) | equivalent |
| (26.8) [eq:P8] | `Chart.block_op` (`Chart/Blocks`) | equivalent |
| (26.9) [eq:P9] | `Chart.loc_blocks` (`Chart/Energy`) | equivalent |

### Section 27: Continuation in two difference coordinates

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (27.1) [eq:P10] | — | not assumed in Lean: its left side is an error term; see Other routes |
| (27.2) [eq:P11] | `Chart.interp_helm`, `Chart.interp_deriv` (`Chart/Interp`) | split into parts, for finitely supported functions |
| (27.3) [eq:P12] | `Chart.second_diff_le` (`Chart/Interp`) | equivalent, for finitely supported functions |
| (27.4) [eq:P13] | `Chart.middle_le` (`Chart/Profile`) | equivalent, with written logarithms |
| (27.5) [eq:P14] | `Chart.harm_approx` (`Chart/Profile`) | equivalent, for Lipschitz functions of bounded support |
| (27.6) [eq:P15] | `Chart.hpow_orthonormal`, `Chart.harmPoly_sample_norm` (`Chart/Powers`) | split into parts, with orthogonality added |
| (27.7) [eq:P16] | `Chart.low_total` (`Chart/Modes`) | stronger: the function need not be even |
| (27.8) [eq:P17] | `Chart.upper_le` (`Chart/Energy`) | equivalent |
| (27.9) [eq:P18] | `Chart.joint_approx` (`Chart/Modes`) | equivalent: the norm by frequency blocks, and the diagonal norm of (27.1) [eq:P10] as an error term |

### Section 28: Recovery of the point coefficient

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (28.1) [eq:P19] | `Chart.annulus`, `Chart.greenQ`, `Chart.readT`, `Chart.greenQ_solves` (`Chart/Green`) | definitions, same: `Λ`, `Γ_q` as a Fourier integral, and `𝒯_q`. The theorem is the equation `B_q Γ_q = δ^{-2} 1_{0}` |
| (28.2) [eq:P20] | `Chart.upper_reading` (`Chart/Green`) | stronger: every family of harmonic polynomials |
| (28.3) [eq:P21] | `Chart.readT_hpow` (`Chart/Green`) | same |
| (28.4) [eq:P22] | `Chart.symRead_approx` (`Chart/Symbol`) | equivalent |
| (28.5) [eq:P23] | `Chart.gramGood_prob` (`Chart/Gram`); `Chart.signal_gt` (`Chart/Trace`) | split into parts: the event, and the bound that contradicts a small signal |
| (28.6) [eq:P24] | `Chart.return_le` (`Chart/Trace`) | equivalent |
| (28.7) [eq:P25] | `Chart.chartField_le` (`Chart/Domain`) | equivalent: the outer bound, for the field of (29.4) [eq:P29], whose columns are finite Neumann sums |

### Section 29: Moving the exterior Schur complement

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (29.1) [eq:P26] | `Chart.form_prob`, `Chart.neumann_close` (`Chart/Form`) | stronger: every power in the tail, explicit remainder |
| (29.2) [eq:P27] | `Chart.centerCols_decay` (`Chart/Sketch`) | stronger: a subspace in place of singular values, every field with the form bound |
| (29.3) [eq:P28] | `Chart.sketch_prob` (`Chart/Sketch`) | equivalent; the left factor enters by its norm |
| (29.4) [eq:P29] | `Chart.chartField` (`Chart/Ridge`); `Chart.path_response` (`Chart/Main`) | definition of the field; the response along a path from every time |
| (29.5) [eq:P30] | `Chart.polyTail_sq` (`Chart/PolyTail`) | equivalent |
| (29.6) [eq:P31] | `Chart.poly_regular` (`Chart/Rotation`); `Chart.ChartMap.orbit_real` (`Chart/Interface`) | stronger: every orbit point of the domain at real angles is covered |
| (29.7) [eq:P32] | `Chart.move_exists` (`Chart/Move`) | equivalent; the holomorphic dependence on the start is not a separate statement |
| (29.8) [eq:P33] | `Chart.move_density` (`Chart/Move`); `Chart.flow_density` (`Chart/Flow`) | stronger: every dimension, abstract holomorphic field |
| (29.9) [eq:P34] | `Chart.ChartFine.exterior` (`Chart/Interface`) | stronger: every start time, both inverses are asserted to exist; the sign of the shift is the opposite one |

### Section 30: Schedule for the lower bound

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (30.1) [eq:realvolume] | `Lower.volumeRows_eventually` (`Lower/Volume`) | equivalent, with the condition `J_ref c_* ≤ π` |
| (30.2) [eq:D3] | `Lower.fineExp`, `Lower.listCost`, `Lower.insertTime`, `Lower.sizeCut`, `Lower.varCost`, `Lower.varDev` (`Lower/Levels`); `Lower.scaleOrder_eventually` (`Lower/Levels`) | definitions, same. The theorem states the order of these scales for large `u` |
| (30.3) [eq:D4] | `Lower.lateScale`, `Lower.lateSlope`, `Lower.testRate`, `Lower.listCut` (`Lower/Levels`) | definitions, same |
| (30.4) [eq:D5] | `Lower.testProducts_eventually` (`Lower/TestRows`) | equivalent |
| (30.5) [eq:D6] | `Lower.testCosts_eventually` (`Lower/TestRows`) | equivalent |

### Section 31: Costs of a sequence of delayed returns

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (31.1) [eq:R1] | `Lower.ForestLaw.moment` (`Lower/ForestLaw`) | premise of the section, with the smaller bound that §32 proves |
| (31.2) [eq:R2] | `AsmPath.Resid.rank` (`Assembly/Path`) | no separate statement: it is the lower bound of the Gram form in (43.1) [eq:L43], see there. The name is the rank bound in the text before the display |
| (31.3) [eq:R3] | `Lower.numOrd`, `Lower.ordRate`, `Lower.ordScale`, `Lower.ordCut`, `Lower.dropFrac`, `Lower.listCut`, `Lower.numLate`, `Lower.lateScale`, `Lower.lateCut`, `Lower.lateSlope` (`Lower/Levels`); `Lower.scaleOrder_eventually` (`Lower/Levels`) | definitions, same. The theorem states the order of these scales for large `u` |
| (31.4) [eq:R4] | `Lower.testRatios_eventually`, `Lower.testProducts_eventually`, `Lower.testCosts_eventually` (`Lower/TestRows`) | split into parts: the first four relations; the product `k₀R_s` against `T`; the last relation |
| (31.5) [eq:R5] | `ord_parts` (`Restoration/ChargeRows`) | the form that is used: at each ordinary level the rank bound is at most `⌈uD^{-.04}⌉ ≤ ηu`; see Differences |
| (31.6) [eq:R6] | `Lower.ForestLaw.joint`, `Lower.incoming_integral` (`Lower/ForestLaw`) | split into parts: the joint bound is a premise, the integration is a theorem |
| (31.7) [eq:R7] | `Lower.partNum_le` (`Lower/PartCount`) | equivalent |
| (31.8) [eq:R8] | `Lower.treeCost_first`, `Lower.treeCost_second`, `Lower.treeCost_quarter` (`Lower/TreeBound`) | split into parts; the constants are 78 and 72 |
| (31.9) [eq:R9] | `Lower.incoming_cutoff`, `Lower.incoming_union` (`Lower/ForestLaw`) | the last term has half the printed constant |
| (31.10) [eq:R10] | `Lower.forestBounds_law` (`Lower/Family`) | equivalent |
| (31.11) [eq:R11] | `Lower.schedule_unmarked` (`Lower/ScheduleReturns`) | equivalent: the two bounds of the last line; the middle constant is `4C_A` |
| (31.12) [eq:R12] | `Lower.schedule_partNum` (`Lower/ScheduleReturns`) | equivalent; the constant is `2C_A` |
| (31.13) [eq:R13] | `Lower.schedule_previous` (`Lower/ScheduleReturns`) | stronger: the factor `C_A` only for `s = 500` |
| (31.14) [eq:R14] | `Lower.prevRows_eventually` (`Lower/CostRows`) | the sum with the powers of (31.13) [eq:R13] in place of `m_prev`; with `Lower.schedule_previous` it is the display |

### Section 32: Selection at the longer time

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (32.1) [eq:L4] | — | no statement that the main theorems use: the finite family with this count is a premise of `select_host` (`Select/Out`), which states the whole section |
| (32.2) [eq:L7] | `reg_count` (`Select/Factor`) | stronger: every threshold from `t_c/4` to `t_c` |
| (32.3) [eq:L8] | `reg_factor` (`Select/Factor`) | stronger: the factor is an explicit matrix, for every threshold from `t_c/4` to `t_c`; the condition `𝒜(v_I) ≤ u²` is a premise of the bounds, and `reg_tile` (`Select/Factor`) verifies it for tiles of cost at most `u^{1.9}` |
| (32.4) [eq:L9] | `super_moment`, `moment_rate` (`Select/Charge`) | equivalent, as an upper integral |
| (32.5) [eq:L10] | `abs_set` (`Select/Sums`) | stronger: one vector for all masks, and every tile of large cost |

### Section 33: Simultaneous comparison on the physical tiles

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (33.1) [eq:L11] | `hybrid_reference` (`Hybrid/Lifted`); `hybrid_out` (`Hybrid/Output`); `select_lift` (`Hybrid/Couple`) | equivalent; the last two state the whole section on one event |
| (33.2) [eq:L12] | `hybrid_abs`, `hybrid_group`, `hybrid_local` (`Hybrid/Abs`) | the first theorem is the display, for the absolute residual, with the constant `1 + 2η`. The other two are the bounds stated after it, for a group of bounded cost and on unit squares; they hold for every vector dominated by the absolute residual |
| (33.3) [eq:L13] | — | no Lean statement; the paper says that it is not needed |
| (33.4) [eq:L14] | `hybrid_trace` (`Hybrid/InitialTrace`) | stronger: every finite weighted family of points on one event |

### Section 34: Evolution with fixed small error

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (34.1) [eq:L15] | `RespGood.entry`, `resp_leg` (`Response/Ordinary`) | equivalent |
| (34.2) [eq:restr] | `resp_sources`, `resp_pairs` (`Response/Maps`) | split into parts: a finite family of maps fixed at the start, and pairs of sites |
| (34.3) [eq:L16] | `leg_sources` (`Sources/Interval`); `leg_sources_small` (`Sources/Forms`) | split into parts: the rate with the dimension `d₁`; the rate `e^{-c_*u}` for a family of at most `e^{a₀u}` spaces of dimension at most `a₀u`, with `λ ≤ 1/100` |
| (34.4) [eq:L17] | `respKernel_start` (`Response/Kernel`) | equivalent, more potentials admitted |
| Lemma 25 [lem:rank] | `rank_proj`, `rankGuard_of_good` (`Response/Rank`) | equivalent: the projection is the spectral projection at the threshold `e^{-c₁av}`, the discarded sum is at most `e^{-c₁av/2}` |
| (34.5) [eq:L18] | `RankRatios` (`Response/Objects`); `late_ratios` (`Response/Schedule`) | equivalent: the first name is the display, as inequalities with one small number, and the theorem verifies it for the late rounds; in place of `v ≤ T` there is the bound of the length of the interval in the premises of Lemma 25 |
| (34.6) [eq:L19] | `rank_proj` (`Response/Rank`) | equivalent, with `c₁/2` for `c₁`: the part left by the spectral projection of Lemma 25 |
| (34.7) [eq:L20] | `frameF_rate` (`Response/FrameF`) | stronger: every real frame with the bounds of order 0 and 1 |
| (34.8) [eq:L21] | `frameLog_drift`, `frameLog_bracket` (`Response/FrameNoise`) | stronger: every `λ > 0` |

### Section 35: Replacing the outstanding diagonal by points

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (35.1) [eq:I1] | `Lower.insertTime`, `Lower.listCost`, `Lower.sizeCut`, `Lower.varDev` (`Lower/Levels`); `jump_scales` (`Jump/Scales`) | definitions, same. The theorem states the inequalities between these scales that the section uses |
| (35.2) [eq:I2] | `op_split` (`Assembly/Joins`); `jumpIn_basic` (`Jump/State`) | equivalent |
| (35.3) [eq:I3], (35.4) [eq:I4] | `resid_mass`, `resid_jump` (`Assembly/PathResid`) | split into parts |
| (35.5) [eq:I5] | `change_pair` (`Assembly/Change`) | weaker rate, see Differences: `e^{-L/32}` in place of `e^{-L/16+o(L)}`; at one fixed order of the weight, which contains the lower orders |
| (35.6) [eq:I7] | `charge_moment` (`Jump/Sparse`) | equivalent: the floor, and the moment with `a = 1/64` and the bound 1. The theorem adds the probability that all tiles of a set are charged, at the rate `1/128`; see Differences |
| (35.7) [eq:I8] | `incoming_weight` (`Jump/Incoming`) | equivalent |
| (35.8) [eq:I9] | `jump_holder` (`Jump/Holder`) | equivalent |
| (35.9) [eq:I10] | `wBound_mul` (`Jump/Weight`) | equivalent |
| (35.10) [eq:I11] | `near_mass` (`Jump/Cells`) | stronger for the first bound: every scaled radius at most one. The power `e^{-L/2+o(L)}` is inserted in the proof of `jump_quad` |
| (35.11) [eq:I12] | `jump_shift` (`Jump/Pairing`) | stronger: every order of the weight, either variable, every shift of scaled length at most `2e^{-L}` |
| (35.12) [eq:I13] | `jump_quad` (`Jump/Pairing`) | stronger: every order at least three |
| (35.13) [eq:I14] | `frozen_inverse` (`Jump/Frozen`) | the existence of the inverse and the bound of `G_b - G`, equivalent; the formula for `G_b` is a step of the proof |
| (35.14) [eq:I15] | `jump_field` (`Jump/Root`) | equivalent |
| (35.15) [eq:I16], (35.16) [eq:I17] | — | no statement that the main theorems use; see Other routes |
| (35.17) [eq:I18] | `jump_kernel` (`Jump/Form`); `jump_moment`, `jump_gap` (`Jump/Column4`); `jump_fourth` (`Jump/Lists`) | split into parts: the kernel, the moments, the gap, the fourth norms of the lists |
| (35.18) [eq:I19] | `Lower.point_sub_boxMean` (`Lower/CellMean`) | stronger: every point of the cell |
| (35.19) [eq:I20] | `Lower.masses_form` (`Lower/DiagonalForm`); `rule_potForm` (`Jump/Kernel`) | split into parts; the second only for the whole family of cells with constant `1/4` |
| (35.20) [eq:I21] | `jump_kernelStart` (`Jump/Kernel`); `jump_node` (`Jump/Output`) | equivalent; the last theorem states the whole section |

### Section 36: Location of the points

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| whole section | `sites_exist`, `path_good` (`Assembly/PathSites`) | this section has no numbered formula. The two theorems state the choice of the points and its use on a path |

### Section 37: Projection of the response to a family of sources

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (37.1) [eq:L22] | `sumN0_rate`, `sumN_rate`, `sumS_rate` (`Discard/Family`) | split into parts |
| (37.2) [eq:L23] | `pair_rate`, `diag_rate` (`Discard/Pairing`) | split into parts |
| (37.3) [eq:L24] | `StartRatios` (`Discard/Numbers`) | premise record, with one number `ε₂` for the limit and two written conditions |
| (37.4) [eq:L25] | `disc_trace` (`Discard/Trace`) | equivalent |
| (37.5) [eq:L26] | `sumN_zero` (`Discard/Objects`) | premise of `disc_late`; the name is the identity of the two forms of its left side |
| (37.6) [eq:L27] | `disc_late`, `late_discard` (`Discard/Late`) | equivalent: at the end of the interval, for a finite family of maps at once |

### Section 38: A centered bound on volume growth

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| Lemma 26 [lem:volume] | `volume_growth` (`Growth/Volume`) | equivalent: failure `e^{-(A₀+2)T}`, for all members of a family of at most `e^{C_F T}` candidates at once |
| (38.1) [eq:L28] | `evo_entries` (`Growth/Evolution`) | equivalent, with one more line on the increments from the start |
| (38.2) [eq:D11] | `growth_gate` (`Assembly/GrowthGate`); `VolumeGood` (`Growth/Volume`) | equivalent for orders at most `u` |
| (38.3) [eq:L29] | `obs_ratios` (`Growth/Times`) | equivalent |
| (38.4) [eq:L30] | `initial_trace` (`Growth/Initial`) | weaker probability `e^{-u^{1.2}}`; the two sums are bounded one by one |
| (38.5) [eq:L31] | `insStep_of_jump` (`Growth/Jumps`); `moved_change` (`Growth/Interval`) | split into parts; `o(1)` is `1/32` |
| (38.6) [eq:L32] | `obs_errors` (`Growth/Times`); `cand_chain` (`Growth/Candidate`) | split into parts: the sum of the bounds of the errors is at most any `η > 0`; the errors of one candidate have these bounds and the total `1/32` |
| (38.7) [eq:L33] | `centered_prod` (`Growth/Centered`) | stronger: every complex matrix and every order |
| (38.8) [eq:L34] | `chain_prod` (`Growth/Retained`); `growth_total` (`Growth/Sum`) | split into parts |

### Section 39: Integration on a section of Gaussian space

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (39.1) [eq:L44] | `cond_flow_density` (`Density/FlowRate`) | equivalent: the change of variables is made at the output |
| (39.2) [eq:D9] | `effShift` (`Density/Cell`); `chart_pair` (`Density/ChartCell`) | the display is the definition `effShift`, same. The theorem is the comparison of the boundary matrices stated after it, with the error `e^{-a₀U}` |
| (39.3) [eq:D10] | `density_on_path` (`Density/PathRow`); `grid_row` (`Density/GridRow`); `shift_compare` (`Density/ShiftLaw`) | stronger: every retained event, by outer measure |

### Section 40: A determinant comparison with a scalar subtraction

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (40.1) [eq:D12] | `Lower.DetHyp.entries`, `Lower.DetHyp.gram` (`Lower/CenteredWitness`); `Lower.augmented_norms` (`Lower/FirstNormBasis`) | premises of the section, as fields of one record; the norms after the columns are added are a theorem |
| (40.2) [eq:D13] | `Lower.centered_frozen` (`Lower/CenteredWitness`) | equivalent: `e^{R/100}` and `εR` for `e^{o(R)}` and `o(R)` |
| (40.3) [eq:D14] | `Lower.derivative_union_law` (`Lower/ChainLaw`) | stronger: every product law with a bounded half moment |
| (40.4) [eq:D15] | `Lower.centered_bordered_event`, `Lower.centered_det_event` (`Lower/CenteredDet`) | split into parts |

### Section 41: A late failure gives the forbidden vector

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (41.1) [eq:D16] | `late_column` (`Witness/Column`) | equivalent |
| (41.2) [eq:D17] | `anchor_weighted` (`Witness/Anchor`) | the weighted bound only, the second of the three; see Differences |
| (41.3) [eq:D18] | `anchor_e1` (`Witness/Anchor`); `witness_split`, `witness_of_eq` (`Witness/Algebra`) | split into parts: the equation is stated by rows |
| whole section | `transfer_gate` (`Witness/Site`); `site_gate` (`Assembly/SiteGate`); `site_level` (`Witness/SitePath`); `late_list` (`Witness/Lists`) | the conclusions of the section, on a path; no numbered formula |

### Section 42: Restoring a component at a late time

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (42.1) [eq:L35] | `factors_of_rank` (`Returns/PatchBlocks`); `late_cols_path` (`Restoration/LateCharge`) | equivalent: the factors exist with the bounds and the number of columns |
| (42.2) [eq:L36] | `change_der` (`Returns/Scatter`) | the norm bound, for every derivative in the four chords; the rank bound has no separate statement, see Differences |
| (42.3) [eq:L37] | `srcForm` (`Returns/Elapsed`); `late_cols` (`Restoration/LateForm`) | the display is the definition `srcForm`, with `‖RGξ‖²` written as `Im⟨ξ, Gξ⟩`; the two are equal by the Ward identity. The theorem is the statement after it: the source bounds for the whole map with this form. For the retained row see Differences |
| (42.4) [eq:L38] | `frozen_decay` (`Returns/FrozenDecay`); `part_tests` (`Restoration/EndData`) | equivalent |
| (42.5) [eq:L39] | `scatter_identity`, `scatter_norm` (`Returns/Scatter`) | split into parts: the identity for `Im J`; the bounds of `J` and of `B_e J B_e`. The bound `‖BJB‖ ≤ 1` follows from the identity and is a step of the proof of the second theorem |
| (42.6) [eq:L41] | — | no separate statement. `late_charge` (`Returns/LateCoeff`) is the step before it, the bound `2m₀d₁ + 1` for the trace norm of `B_e J B_e`; see Results without a Lean statement |
| whole section | `restore_gate` (`Restoration/Return`); `next_record` (`Restoration/NextRecord`) | the conclusions of the section, on a path; no numbered formula |

### Section 43: Proof of the linear time proposition

| Paper | Lean declaration (file) | Relation |
|---|---|---|
| (43.1) [eq:L43] | `list_gate` (`Assembly/ListGate`); `lists_zero` (`Assembly/PathStart`) | equivalent: the constant grows by a fixed amount at each stage |
| (43.2) [eq:L45] | `node_removal` (`Assembly/Removal`) | equivalent; the covering number has the logarithm `δτ²/log(2+τ)` |
| (43.3) [eq:L46] | `AsmPath.Forest` (`Assembly/Path`); `Lower.forestBounds_law` (`Lower/Family`) | the display is the definition of the event; its probability is the theorem |
| (43.4) [eq:L47] | — | no statement of its own: its rows are the records `WitnessRows` (`Witness/Rows`), `Lower.TestProducts` and `Lower.TestCosts` (`Lower/TestRows`) |
| whole section | `path_exists` (`Assembly/PathExists`); `last_leg` (`Assembly/LastLeg`); `lower_of_path` (`Assembly/Lower`); `lower_of_gates` (`Assembly/Joins`); `lowerGood_closed` (`Assembly/Endpoints`) | the steps of §43.5 and the end of the proof of Proposition 15; no numbered formula |

## Results that are weaker in form

Each group lists what the paper writes, what Lean states, and why this suffices.

### Added hypotheses and side conditions

No public statement is affected: every condition below is proved at each place where the result is applied, and the theorems behind Propositions 15 and 16 have none of them in their signatures.

| Place | Paper | Lean | Why it suffices |
|---|---|---|---|
| (14.1) [eq:F20], §§15.3–15.4 | `‖C‖_{2→4} ≤ C_*` | the global bound `‖C‖_{4/3→4} ≤ A²`, and `ℓ ≤ L` | the paper notes that it implies the printed bound; the tests of the stop contain it |
| (15.2) [eq:labels] | no upper bound of `p` with labels | `p ≤ 1 + log L²` | true for each `p` that is used |
| (15.5) [eq:F37] | one fixed partition for the local tests | rectangles with corners in a set of at most `e^{Cp}` cut points | the partitions of all nodes are among them |
| §15 | fixed data | `|E| ≤ 4`, a polynomial bound of the matrix at the start, orders 0 and at least 60, high order at least 600, `ρ₀ ≤ 1/32` | all hold in §§24, 25, 34 |
| (15.5) [eq:F37], (15.2) [eq:labels] | the stop tests the empirical error | it tests cell masses, comparison of windows, shells, compactness and tails; the empirical error is a conclusion | the first contact may be another node, and the premise (15.2) [eq:labels] is supplied up to that node |
| §16.1 | a map of the finite family | `e^{p/100}‖Df‖² ≤ K₀L²‖f‖²` | true for sources of polynomial size |
| §16 | stop of Proposition 18 [pr:sources] | it also tests the mass constant and `J₀`, `J_ν` | conclusions of Proposition 17 [pr:continuation] |
| §17.3 | form symbol without a condition | `Y ≤ e^s` for the lower bound | `Y ≤ 1/2` by (17.4) [eq:W4] |
| §17.3 | `𝓛` is positive | the sign is a written premise | always true |
| §18.2 | slope of the conjugation weight on each bond | Lipschitz in the maximum distance for all pairs | all weights are functions of Lipschitz functions |
| §18.2 | change of the matrix after the rest | `l ≤ 𝔟^{30A_b}` | `A_b` is chosen after the power of the side |
| §22.1 | `h² = u/M` | `hL ≥ 2`, `1 + log(1/h) ≤ 8u` | follows from (11.3) [eq:meshbudget] and the side |
| (23.18) [eq:G57] | blocks of diameter `O(ℓ′)` | diameter at most `u^{31}(1 + log u)` | the blocks of §§17–20 have it |
| (25.2) [eq:G96] | number of joins and size of the box | `200(N+1) < k` | `N = O(log u)`, and `k` grows like `e^{4√u}` up to powers |
| (25.4) [eq:G98], §25.4 | directions of the retained space | `∑a² ≤ u e^T`, lower constant at least `e^{-T/2}`, end of the interval at most `T` | true for unit directions and the constants of (25.4) [eq:G98] |
| (25.5) [eq:G99] | guards along the interval | guards at the end node only, `√(u/M) ≤ 1/200`, all remaining tiles active | the event is larger, and the rest holds for large `u` |
| (25.7) [eq:G101], §41.1 | loss `e^{o(t)}`, `‖Δ_S‖_{∞→1}` | loss `e^{αt}`, sum of the absolute values of the entries | the signed blocks are bounded in this larger quantity |
| §25.5, (25.8) [eq:G102] | `e^{o(t)}` | `e^{αt}` with `α ≤ θ/1000`, area of the patch at most `u^{Cd}`, change at distance at least `e^{4t}` | `α` is chosen after `θ`; the separation is `e^{10t}` |
| §25.6 | total and own change agree within `4e^{3t}` | within `e^{4t}/h` | the separation of the tiles is `e^{10t}/h` |
| §25.1 | (A) and (B) | `0 ≤ q < 1`, `k ≥ 5`, `ℓ ≥ 1/4` written | part of (A) and (B) |
| (30.1) [eq:realvolume] | small `c_*` | `J_ref c_* ≤ π` | `c_*` is chosen after `J_ref` |
| (31.1) [eq:R1] | moment bound | right side with `e^{-H_act #/128}` | this is (32.4) [eq:L9] |
| §31.3, §32.4 | `e^{12T + o(T)}` tiles | at most `e^{12T}` | there are `e^{10T + o(T)}` fine tiles |
| (35.3) [eq:I3], §36.2 | a power of `u` for the local second norm | a constant fixed before the threshold of `u` | the bound that §33 supplies is a constant |
| (37.3) [eq:L24] | a limit | one small number, `γB_* ≤ p`, `∑‖x_j‖₁² ≤ u^e` | true for the families of §§37, 38, 42 |
| §38.1 | `C₀`, `R_*` large | `C₀ ≥ 61R_*` | both are free |
| §38.2 | labels and weights | distinct sites, `0 ≤ w ≤ L⁴` | true for the chosen sites |
| §40 | norms after columns are added | `B₊*B₊ = Im C₊` and the two bounds are premises | proved for the matrices of §41 |
| §41, (31.11) [eq:R11] | the bound of the active charge is understood | it is a clause of the event | true on the event by §31.4, without a cost in probability |
| (43.2) [eq:L45], (43.3) [eq:L46] | guards | they contain the events of the original field | their probability is counted once for the path |

### Narrower ranges and special cases

No public statement is affected: each range contains every case in which the result is used.

| Place | Paper | Lean | Why it suffices |
|---|---|---|---|
| §§14–43 | Brownian evolution, all times | a Gaussian grid with truncated draws, all nodes; the time integrals are sums | Propositions 15 and 16 are for the original Gaussian matrix, see Conventions |
| (15.4) [eq:dictionary] | `ℓ_i ≫ 1` at the start | `uβ_i ≤ 1`, so `ℓ_i ≥ u` | §§24 and 34 start in this range |
| §15.4 [sub:continuation-4], compactness of `P_s` | finitely many accuracies `ε` | `leg_compact` (`Leg/Spatial`): the accuracy `1/24` | the only one used |
| §16.1 | weights Lipschitz in the graph distance | Lipschitz in the maximum distance | costs a factor `2^j` in the constant of order `j` |
| §17.1 | `hn ≍ u^{B₀}`; `d = 0` | `u^{63} ≤ γl²`, `l ≤ u^{B₀+1}`; `d = 0` only through the coarser square of (23.2) [eq:G41] | `B₀` may be increased |
| §§17.3–18.2 | all Lipschitz functions | a finite family | the tests are finite in number |
| §18.2 | potential of size `u^{-400}` in a restart | `γu^{-400}` | the steps that occur are smaller |
| §18.1 | passive widths 0 to a power of `u` | dyadic widths at most one; larger ones by `N_ω ⪯ I/ω` | gives the same bounds |
| after (22.1) [eq:G25], the version on squares | complex functions | `restart_point_box` (`Restart/Scale`): real functions on rectangles; (22.1) itself is for complex functions | apply it to the real and imaginary part |
| (22.2) [eq:G28] | supremum over time for both fields | only for the original field | the grouped field is read at one time |
| (23.5) [eq:G44] | any bounded scalar | scalar in `[0, 1]` | covers the two scalars used |
| §§26–28 | lattice functions | finitely supported, or Lipschitz of bounded support | all functions there are cut off |
| §29.2 | polynomials with values in a Hilbert space | finitely many complex components, first derivatives | the fields are finite matrices |
| §25.5 | charts also after a small second field | only for the original field | the second field is covered by the gauge of Lemma 20 [lem:annular] |
| (34.2) [eq:restr], (34.3) [eq:L16] | maps known at the start | a finite family with `∑‖x_j‖₁² ≤ u^e`, `λ ≤ 1/100` | the families of §§37, 38, 42 |
| §35 | any off-diagonal term of polynomial scale | only the signed blocks | this is the matrix at that time |
| (35.19) [eq:I20] | every `ε > 0` | the whole family of cells and the constant `1/4` | the value used; subfamilies have their own lemma |
| §36.1 | comparable sides | side `32N + 1` | one admissible choice |
| (37.6) [eq:L27] | the time of the projection | a node in `[δt, δt + 1]`, conclusion at the end of the interval | read only there |
| §43.4 | all cells for the ordinary lists | centers in a net of polynomial size | every patch is near a center of the net |

### Weaker constants and rates

No public statement is affected: the arguments need only some fixed power, or some fixed fraction of the exponent, and the margins in the later sections absorb the loss.

| Place | Paper | Lean | Why it suffices |
|---|---|---|---|
| (12.1) [eq:S5] | every exterior | almost every exterior, weighted form | the bound is integrated |
| §17, (17.8) [eq:W8] | errors `u^{-10^{-14}}`, tolerance `u^{-.01}` | fixed smaller powers, such as `u^{-10^{-18}}` | only a negative fixed power is used |
| before (17.4) [eq:W4] | distance of the root to the edge with a relative error | between `γu/2` and `2γu` | the order of size is used |
| (17.7) [eq:W7] | one logarithm | another cut of the low frequencies, an extra `(1+log u)/u`, factor `ε + u^{-1/2}` | absorbed in a fixed power |
| §17.4, (17.9) [eq:W9] | barrier with drift `-2X + o(1)` | barrier `a(e^{7s} + 1/10)`, drift `-(15/11)X + 1/8`, written powers of `log u` | the fourth moment stays bounded in the same way |
| §18 | errors `O(ε^{1/15})`, decay by the square root of the length factor | `u^{-.05}`, decay by its fourth root | still beats every power |
| §20.2 | drift `Λ A_v/√u` | one more logarithm | absorbed |
| (21.8) [eq:W31] | formula of the diagonal | only its bound, inside (21.9) [eq:lintrace] | only the bound is read |
| §25.2 | blocks of comparable size | only upper bounds of diameter and number | no lower bound is read |
| §23.1 | relative error `O(h/h′)` | `3h/h′ + h′` | both are negative powers of `u` |
| (17.3) [eq:W3] on the fine lattice | eigenvalues above `t` | above `t - kε` | `kε` is small |
| (23.14) [eq:G53] | `O(u)` for the inverse | `u^{C₀}` | a fixed power is enough |
| Lemma 21 [lem:warm-lift] | the same output | moments, masses and orders with a written small margin | the margin is arbitrary |
| §25.6 | `1 + o(1)` | factor 2 | only constants change |
| after (25.11) [eq:G105] | logarithm `7θt`, form constants up to `O(r_t/u)` | `18θt + 1`, form constants fixed before the high order, empirical error raised by `u^{-1/40}/2` | the next interval starts from any such data |
| §25.5 | `exp(-cu e^{θt/16})` | `e^{-aT}` for every `a` | the union bound needs only this |
| (25.8) [eq:G102] | second norm of the difference | its consequence: near the cell means on a list, norm `e^{-θt/200}` | this is what (43.2) [eq:L45] reads |
| (26.3) [eq:P3], (26.6) [eq:P6] | product formula; error with eight derivatives | the properties of the factors; error in the weighted second norm | the energy bound uses only these |
| (27.5) [eq:P14] | tail `(4/10)^J e^{10U}` | tail `e^{-10U}` with `J = ⌊100U⌋` | the form used in the approximation |
| (29.3) [eq:P28] | the factor `I - G′[q]` is kept | its norm is used | polynomial loss |
| Proposition 23 [pr:chart] | field and test by formulas | they exist with the stated properties | later sections read only the properties |
| (31.9) [eq:R9] | last term `a H_act #/4` with `a = 1/64`, that is `H_act #/256` | `H_act #/512` | only a constant times the number of tiles is used |
| §31.4 | `u^{O(1)}`, constants `C_A` | constant 1 with an abstract width, constants `4C_A`, `2C_A` | the final bounds are the printed ones |
| §34.2 | sum of the absolute diagonal entries | absolute value of the trace | the Gaussian form uses the trace |
| after (35.6) [eq:I7] | a moment bound `e^{o(#)}` with a fixed `a > 0`. For the probability that all tiles of a set are charged, (32.4) [eq:L9] and the floor give the rate `1/64 + 1/128 = 3/128` | this probability at the rate `1/128`, no measurability of the charge | any fixed rate is enough |
| (35.5) [eq:I5] | rate `e^{-L/16+o(L)}` | `e^{-L/32}` | only a fixed fraction of `L` is used |
| (33.2) [eq:L12], (35.3) [eq:I3] | `u^{.02}`, 1 | `u^{.025}`, 2; on every sample, as the arrays are zero off the event | absorbed |
| §36.2 | rate of the moved rows | `e^{-L/8}`, `e^{-L/2}` | enough for (38.5) [eq:L31] |
| §38 | remote terms | rate `e^{-e^t/20}` in the norms of order 2 and 4 | far below what is used |
| (38.4) [eq:L30] | one bound for the sum, failure `e^{-cu^{1.3}}` | each part at most `2u^{1.3}`, failure `e^{-u^{1.2}}` | beats `e^{C_F T}` candidates |
| §38.3 | trace after the projection `e^{-c₁a′s}` | `e^{-c₁a′s/2}` | only a fixed fraction is used |
| (38.7) [eq:L33] | `o(1)` | at most 1 | enough for the product |
| §38.3 | changes at all sites of the enlargement | at the nominal and the selected sites, at most 1 | (38.2) [eq:D11] reads these sites |
| §39.1 | separate factors | one factor `e^{2H₀}` | below the gain of the Gaussian density |
| (40.2) [eq:D13], §40.2 | `e^{o(R)}` | `e^{R/100}`, a slightly smaller rate in the inverse | the gain is a larger multiple of `R` |
| §41.2 | form constant `1/8` in the extension test | `1/4` | the chart needs `1/4` |
| (42.3) [eq:L37] | retained row `e^{-t/200}`, discarded part `e^{-γ₁at}` | `e^{-bt}/2` with `b ≤ 1/250`, discarded part `e^{-γ₁at/2}` | `b` is chosen with the later constants |
| §§42.2–42.3 | `o(t)`, charge `2m₀d₁ + o(1)` | `18τt`, charge `2m₀d₁ + 1` | the bound printed in (42.6) [eq:L41] is `C_*(m₀d₁ + 1)`, so a bounded term is allowed |
| §43.1 | all even orders in a range | orders 0, 60 and `60 + 2n` with `n` returns left | the others are between them |
| (43.2) [eq:L45] | covering logarithm `C(τ + τ rank + Λ)` | `δτ²/log(2+τ)` for any `δ > 0` | small compared with the exponent of (43.2) [eq:L45] |
| §38.3, §43.4 | counted by labels | inside the events of the selected sites and of (43.3) [eq:L46] | the total probability is the same |
| §43.5 | `kR` at least `u²` up to small powers | `kR ≥ u^{3/2}` | enough for the sum over the sites |

### Order of the constants

No public statement is affected: at every use the constants are fixed before the threshold of `u`, so a constant that may depend on one more fixed number does no harm.

| Place | Paper | Lean | Why it suffices |
|---|---|---|---|
| §18.2 | slope, lowest width, rate by absolute constants | the slope constant comes first; widths and rates depend on the power of the side | the power is fixed first |
| (17.8) [eq:W8] | constant without a dependence | it depends on the power of the side, which is above 40 | same |
| §18.4 | `H₀`, `H₁` before the stage length | after it | the stage length is fixed before the tests |
| (27.4) [eq:P13] | power hidden in the notation | chosen after `c₀` | one power serves all `c₀` |
| §23 | constants of the center and of the moments | chosen after the exponent of the coarser lattice | this exponent is chosen first |
| §25.1 | low data opened twice | low data fixed once before the high orders | no circle |
| Proposition 18 [pr:sources] | constants of the start last | the lowest constants may depend on them | not read by the users |
| §35 | estimates kept up to `e^{-c₁L}` | each constant loses a fixed small amount | the loss is fixed before the threshold |
| (38.2) [eq:D11] | size of the scalar | `u^{C(A₀)}` | `A₀` is fixed first |
| §42.1 | `δ`, `γ₁` before `b₀` | `δ` after `b₀` | the proof does not use the dependence |
| §32.1 | constants independent of `c_*` | they may depend on `c_*` | read after `c_*` is fixed |

### One half of a statement, or a clause left out

No public statement is affected: the part that is stated is the part that is used, and the rest either follows at the place of use or is not needed.

| Place | Paper | Lean | Why it suffices |
|---|---|---|---|
| Proposition 19 [pr:warm] | `o(1)` | at most `ε`, uniformly in `c_*` | thresholds are fixed before `u` |
| (17.4) [eq:W4] | asymptotics of `Y` and of the real part | bounds up to a logarithm, and a lower bound of `1 + Re P̂₀` | enough for the first interval |
| (21.3) [eq:W27] | third bound by `u` | by `1 + log(1/h)` | elementary for `u ≥ 1` |
| (22.5) [eq:G32] | two bounds | the first | the second is not used: the proof of `quad_form` (`Lift/Quad`) bounds the second norm of `f` by its `H¹` norm |
| (22.2) [eq:G28], (22.3) [eq:G29], §22.3 | increments in the length of time; uniqueness for complex marks | not stated; uniqueness for real marks | not used |
| §23.3, §25.6 | fixed points are measurable | existence and uniqueness only | measurable versions are stated where a probability is taken |
| (25.9) [eq:G103] | two norms for each column | `patch_columns` has both; `elapsed_patch`, which prepares the change of the root, repeats only the first | the second norm is not read there |
| (25.11) [eq:G105] | bound of `Q_{A(vd)} - Q` at every point of the segment | inside the segment only `‖Q‖ ≤ (1+q)/2`; the full bound at the end. The bound of `K` holds on the whole segment | only the end is used |
| (31.5) [eq:R5] | the rank bound `T_ℓD^{-.00006}` at each level and the sum over the levels | at each level the bound `⌈uD^{-.04}⌉ ≤ ηu` | one level is restored at a time. The bound by `T_ℓD^{-.00006}` is a step in the proof of `level_cover` (`Assembly/OrdCover`) |
| (25.4) [eq:G98] | number of eigenvalues above `e^{-2ηt}` | a subspace of dimension `c₂k/log(2+k)` with a written lower bound of the form | the later sections use the subspace |
| §25.5 | distance to a maximum of the row | distance `1/2` to a site of the region | no maximum is read |
| (20.5) [eq:L6], §33.4 | fourth norm up to `1 + o(1)` | only the upper bound | only this is used |
| (33.3) [eq:L13] | a two-sided identity | no statement | the paper says it is not needed |
| (29.7) [eq:P32] | holomorphic dependence on the start | its uses are stated: injective, covering, (29.8) [eq:P33] | no other use |
| (42.2) [eq:L36] | the rank and the norm of `∂^lΔ` | the norm only | the terms with a differentiated change are bounded by the sum of its entries, in the proof of `elapsed_patch` (`Returns/PatchBlocks`), so no rank is needed |
| §39.2 | two multipliers | their quotient, and one of them positive | only the quotient enters |
| (41.2) [eq:D17] | three bounds in one display | the weighted one is `anchor_weighted` (`Witness/Anchor`) | the bounds of the maximum and of the values at the sites have no separate statement; they are steps in the proof of `site_level` (`Witness/SitePath`) |
| (38.5) [eq:L31] | both sides of the discarded trace | the increase only, with a larger factor | only an upper bound is used |

## Three small corrections of the text

- After (23.11) [eq:G50] the row mass of the marked diagonal is bounded with the constant `C_*`. The Cauchy–Schwarz inequality with (23.1) [eq:localdiag] gives `C_*^{1/2}`. This is the constant of `localDiag_rowMass` (`Lift/RowMass`). Since `C_*` stands for any constant there, nothing else changes.
- The threshold `H_act = D^{1.4}` is used in §31.3, in (31.9) [eq:R9], and is defined only in §32.3. In Lean it belongs to the parameters of the schedule.
- The event `𝒲` in the bound before (31.9) [eq:R9] is described only in §35.1. It is the reached warm event.

## The remaining differences, section by section

These concern an internal lemma, a formal choice, or a statement that is stronger than printed.

- **§11.** The two endpoints have written thresholds; the side of the square is even, and `Lower.HostParams` (`Lower/Volume`) has `|log(hN) - 5T| ≤ η`, which for small `η` is the printed condition. In Proposition 16 the distance `4 - |v|` serves both edges.
- **§§12–13.** The averaging formula is an equality with a written density, on the torus and in the plane. The counts are positive with positive probability for every `M > 0` and every Borel set of positive measure.
- **§14.** The coordinates of the calculus are written as a noise coefficient and a generator, so that the same formulas serve each later function of the state.
- **§15.** One statement covers both choices of `p`, with the map of labels and the comparison event as parameters. The primitive in §15.4 is bounded on every window, and the bracket is bounded for every admissible weight.
- **§16.** The regularizer is a multiple of the Euclidean norm of the coefficients, and general norms enter through an almost orthonormal basis. The failure probability is a sum over the spaces with a rate that does not depend on the dimension. The weights are `(1+ρ)^b`.
- **§17.** `𝔟` is a variable with `𝔟 ≤ 2u` and `u ≤ 𝔟^{A_b}`. The free estimates hold for every point near the edge, and the free fourth moment for the whole planar kernel. The comparison of the forms holds for all pairs of times. Smooth continuation in explicit balls is stated at each node.
- **§18.** One step is a statement on a frame of the grid with a list of tests; joins admit any correction of the stated size. The first rows hold for every admitted choice of exponents, and all rates are free. The displacement tests, the fixed shifts, the restart and the join have separate theorems: `displacement_holds` (`Stage/Displacement`), `fixedShift_holds` (`Stage/FixedShift`), `restart_holds` (`Stage/Restart`), `borelJoin_holds` (`Stage/BorelJoin`).
- **§§19–20.** The exponents of the lists are written powers of `𝔟`. The number of lost directions in one join and the drift of the fourth moment are explicit. The sources need only a bound of their norm. The lists hold for at most `u` columns after the change to physical units.
- **§21.** The estimates hold for every radius at least 1 and every mass at least 1; balls are squares in the maximum distance; an antiperiodic function is a periodic one with a shifted frequency. The disks of §21.6 may be any family with the covering property, and `Annular.physical_list` (`Annular/Lists`) needs the equation only near the center.
- **§22.** The moment order in (22.2) [eq:G28] is free. The interpolation in (22.6) [eq:G31] is an explicit coupling. The decay in (22.7) [eq:G40] has one parameter for the logarithm of the entries, and the edge scale is `h² = uγ`.
- **§23.** The number, norm, rank and diameter of the signed blocks share one bound `u^κ`. The squares of the fine lattice are unions of fibers of the map of the lattices, and the representatives are points at pairwise distance at least half a step. The direct lattices are covered for every `0 < h ≤ 1`. The orders of the incoming moments are explicit.
- **§24.** Signed blocks and points are one record, with points of size at most a negative power of `u`. The first line at order `2k` is estimated by convolution with the row of the state.
- **§25.** The thresholds, the number of returns (44992) and `K = 130000` are explicit. The law of a chart, its extension to the field and the union over charts are separate statements. The frozen region of a set of tiles is its whole neighborhood of radius `4t`. The passive diagonal for all widths at least 1 and the bounds (20.5) [eq:L6] are also part of the output of a glued square. The forests are cut off by `forest_cutoff` (`Common/ForestTail`) and `forest_empty` (`Common/ForestTail`), and the start is `warm_start` (`Common/WarmStart`).
- **§§26–28.** The dual norms are bounds of a pairing with finitely supported functions. The estimates hold for every mesh and every pair of frequencies, with written logarithms. The Gram bound does not need even coefficients, and conclusions hold at every point `o` and every complex sketch matrix.
- **§29.** The chart has boundary columns numbered by side and position, `32N ≤ n ≤ 32N + 8`, and the rank of the sketch is `min(⌈C_r u³⌉, 4n)`. The inverse with a shift has its own bound. The constants are `20(1 + V)` where the paper has a small error.
- **§§30–31.** The levels are one list, with the last rounds after the ordinary ones. The distance of the tiles is an arbitrary symmetric function and the outcomes of the tests an arbitrary predicate. The rows are written with `u` for `T`.
- **§32.** A primary square has a state for each subset of its nine fine tiles, so every set of fine tiles can be a mask. The rejection exponent is `2^{19} log 36`. The conditional moment of one position is at rate `1/8`.
- **§33.** The section is one event of failure probability `e^{-(A₀+1)T}`. The passive diagonal is controlled for every width at least 1. The three rows of §33.6 hold for every family of tiles that satisfies the charge bound.
- **§34.** The gaps at the start and along the interval are parameters. The constants of the frame are written, and the frame bounds do not need its construction.
- **§35.** `o(L)` is one logarithm `b = C(1 + √i + log u)`, and the final rate is `1/32`. The new root is unique among all positive roots. The Gram estimate is for the quadratic form and for arbitrary columns of first norm at most 1. The anchors may be any points of their cells.
- **§36.** The estimates before the choice of the points hold at every site of a box and in every box of the fine tiles. A box without a success keeps its first candidate, so that the choice is defined everywhere. The test at a site is an input with a probability and a radius of dependence.
- **§37.** The maps form a finite family, and all single sites are treated in the same event. The lower order terms have a positive floor. The constants are `γ = c₁δ/8` and `γ₁ = c₁δ/256`.
- **§38.** The successful estimates on a path are one record. The constants are `γ = min(c₁a′/32, 1/256)` and `c₂ = 1/40`. The bounds at the start are stated for all weighted families of sites at once.
- **§39.** The later draws are functions that the event does not see. The curve needs only a Lipschitz bound. For a literal shift the omitted labels are those of the site itself.
- **§40.** The union bound is for one list at a time. The derivative estimate has the constant `4n⁴A²`.
- **§41.** The late lists come from a rule for the path, with `k_*` sites at written distances. The forcing site may lie outside the region. The comparison of two points on a segment is made for the pencil of the original field, up to `e^{-U}`.
- **§42.** The rank and the charge use the maximum over the parts of the level. The rows of different branches differ by at most `exp(-e^{2t})`. The probabilities are counted inside the events of the selected sites and of the forest.
- **§43.** The fixed constants, their order and their ranges are explicit records. The state before a change is part of the record of the next stage. The frames of the lists are the first success in a dense sequence, so that they are functions of the past. The constant of the entry term is chosen after the first interval and before the others.

## Other routes: places where the Lean proof does not follow the printed proof

**Small cores (§§11–13).** The paper proves (11.4) [eq:S1] by (12.2) [eq:S7], (13.2) [eq:S9] and (13.3) [eq:S10]. Lean has no statement of these four displays. For the inward windows the small radii are controlled together with all other radii by the lower bound on the radius of §68: `smallRadius` (`Across/Cells`) and `acrossBounds_of_lower` (`Across/Main`). At bounded energies the small cores are excluded by `space_small_cores` (`Plane/Small`), the bound (5.10) [pt:smallcores] of §5, whose proof is the cutoff argument behind (12.2) [eq:S7]; it is carried out at `h = λ` in `small_radius_bad` (`Window/Small`), `small_cores_le` (`Window/Small`) and `core_mass_le` (`Window/Cores`). The conditional ratio in (13.3) [eq:S10] is not needed: the conditional law is treated in §70 by `cond_edge` (`Public/Fraction`) and `cond_second` (`Public/Fraction`). The density bound (12.1) [eq:S5] is proved and is used for the local density of states.

**Discrete time (§§14–43).** The proof runs on a Gaussian grid. The paper's statements on Brownian paths are not proved in continuous time.

**The source space (§16.3).** The increments are estimated in the quotient by the current metric. The paper freezes the metric and takes powers.

**Smoothing (§17.4).** The one inequality behind (17.8) [eq:W8] is replaced by a splitting of the kernel into a nonnegative self-adjoint smoothing part and a small self-adjoint remainder. The barrier on the first interval grows until `log u`.

**Lists of columns (§§19–20).** The first interval uses the bound `J ≤ 𝔟^{.0033}` in place of a smoothed row. The cut at the intermediate time uses the absolute value of the matrix at the level `(log u)⁴`. The remaining cuts are dyadic. The union over the lists is a separate theorem, `lists_union` (`Lists/EdgeLists`).

**The small square (§21).** The bound (21.7) [eq:wickglobal] uses Young's inequality as in the paper, but no pointwise bound with a logarithm before it. An interpolation bound in `L⁴` replaces the embedding of `H^{1/2}` in (21.4) [eq:W28]. Chebyshev polynomials replace the root of the characteristic equation in (21.13) [eq:W35]. The commutators in §21.6 use first differences only.

**Local estimates (§22).** The original field and the marked diagonal enter through a bound for the quadratic form ((22.3) [eq:G29]), not through the operator norm. (22.2) [eq:G28] is used at one time with moments of order `u⁴`.

**Lattices without a passage (§23.1).** For these the event is the form bound (22.3) [eq:G29] of the potential at the end time: `direct_event` (`Lift/Direct`). The paper does not write an event for this case.

**Interval on the physical lattice (§24).** The spacing of the labels for the comparison event and the spacing for the sources are two different numbers. The paper uses one.

**Returns on the common space (§25).** One component is changed at a time, with its own charge in place of the bound `r_t` for the whole change. The signed change is written as `W D Wᵗ` with a bound of the first norms of the columns of `W`; the paper uses a basis of the range. The slopes and radii of the conjugations are `9/8`, `7/4` and `4` times `t` in the exponent, where the paper has `3/2` and `3`. The regularizer is written in the coefficients. The directions of the retained space are taken from a countable dense family fixed in advance. The frozen region is a full neighborhood of the tiles, so no union over charts is needed.

**The trace estimate (§§26–28).** (27.1) [eq:P10] is not assumed; its left side is kept as an error term, and the contradiction is `Chart.signal_gt` (`Chart/Trace`). The central matrix is controlled on a subspace of finite codimension, not by its singular values.

**The chart (§29).** The change of the exterior matrix is given as a flow with densities, Lipschitz bounds and complex form bounds. The complex rotation and the holomorphic continuation of the final map are not separate statements.

**The site expansion (§32).** The moment of one position comes from the exponential moment of the displacement at rate `1/8` and from the probability of a rejection, in `sel_position` (`Select/Cost`). The paper uses the distance to the accepted set and (13.4) [eq:S4]. (13.4) [eq:S4] itself is in the library Anderson2D and is used elsewhere.

**The physical tiles (§33.5).** The fixed power of the separation is 200 in place of 120, because the sum of the signed blocks is bounded more crudely.

**Points for the diagonal (§35.4).** (35.18) [eq:I19] uses a Poincaré inequality on the cell and (35.19) [eq:I20] a local fourth norm. The paper uses Neumann modes and an eighth norm. (35.15) [eq:I16] and (35.16) [eq:I17] have no statement that the main theorems use: the comparison of the quadratic forms, the moments and the lists are read from (35.17) [eq:I18], that is from `jump_kernel` (`Jump/Form`), `jump_moment` (`Jump/Column4`), `jump_gap` (`Jump/Column4`) and `jump_fourth` (`Jump/Lists`).

**Location of the points (§36.1).** One deterministic sketch matrix is fixed for each late time, by averaging over the Gaussian matrix. The paper keeps independent Gaussian sketches.

**Projection to the sources (§37.3).** The positive orders at the start come from pairs of sites and (34.2) [eq:restr], not from (34.4) [eq:L17] at the time of the projection.

**Density on a section (§39.1).** The change of measure is made at the output, so the reverse covering is not needed. The failures are divided by type and by forcing site before densities are compared.

**The forbidden vector (§41.2).** (41.3) [eq:D18] is proved by rows, on the chart with its boundary layer and outside it: `anchor_e1` (`Witness/Anchor`), `witness_split` (`Witness/Algebra`), `replace_center` (`Witness/Replace`) and `extTest_prob` (`Witness/OpTest`). The shift at the point is absorbed by positivity. The paper uses a rank-one formula.

**Restoration (§42).** The slope along the segment and the threshold are again `9/8` and `7/4`. The number of columns is at most `e^{bt/8}`, which replaces a logarithm of `o(at)`. (42.6) [eq:L41] has no statement of its own: the bound for the trace norm of `B_e J B_e` is a premise of `elapsed_patch` (`Returns/PatchBlocks`), which `late_charge` (`Returns/LateCoeff`) supplies. The charge is taken with the largest number of parts of the level.

**The end of the proof (§43).** The low orders on the stage with `n` returns left are 0, 60 and `60 + 2n`. The empirical errors are chosen backwards, after the high orders. The steps from (43.4) [eq:L47] to (L) [eq:lower] are `path_exists` (`Assembly/PathExists`), `last_leg` (`Assembly/LastLeg`), `lower_of_path` (`Assembly/Lower`) and `lower_of_gates` (`Assembly/Joins`).

## Results without a Lean statement of their own

No Lean statement of the results in this table is used by the main theorems.

| Paper | What is used |
|---|---|
| (11.4) [eq:S1], (12.2) [eq:S7], (13.2) [eq:S9] | the lower bound on the radius (§68) and (5.10) [pt:smallcores] |
| (13.3) [eq:S10] | the conditional law of §70 |
| (17.5) [eq:W5] | (14.2) [eq:F21], in the units of §17 |
| (27.1) [eq:P10] | an error term in (28.4) [eq:P22] to (28.6) [eq:P24] |
| (31.2) [eq:R2] | the lower bound of the Gram form in (43.1) [eq:L43]: `list_gate` (`Assembly/ListGate`), `lists_zero` (`Assembly/PathStart`) |
| (32.1) [eq:L4] | a premise of `select_host` (`Select/Out`), which holds for the families of lists that are used |
| (33.3) [eq:L13] | nothing; the paper does not need it |
| (35.15) [eq:I16], (35.16) [eq:I17] | (35.17) [eq:I18] |
| (42.6) [eq:L41] | the step before it, `late_charge` (`Returns/LateCoeff`), and the consequences: the differences of (25.10) [eq:G104] with this charge in `elapsed_patch` (`Returns/PatchBlocks`), and the next state in `next_record` (`Restoration/NextRecord`) |
| (43.4) [eq:L47] | the rows of its exponents: `WitnessRows`, `Lower.TestProducts`, `Lower.TestCosts` |

(11.1) [eq:clock], (11.2) [eq:optical], (28.1) [eq:P19], (29.4) [eq:P29], (30.2) [eq:D3], (30.3) [eq:D4], (31.3) [eq:R3], (35.1) [eq:I1], (39.2) [eq:D9], (42.3) [eq:L37] and (43.3) [eq:L46] are definitions. (11.3) [eq:meshbudget], (14.1) [eq:F20], (15.2) [eq:labels], (15.1) [eq:F35] at the start, (31.1) [eq:R1], (37.3) [eq:L24], (37.5) [eq:L26] and (40.1) [eq:D12] are premises of their sections, in the paper as in Lean.

# Part III. The proof of the upper bound and of the scaling limit, §§44–71

This part compares §§44–71 of the paper with the library. It covers Proposition 27 [pr:initial], Lemma 28 [lem:screen], Proposition 29 [pr:decay], Lemma 30 [lem:strip], and the displayed formulas of these sections. File names are relative to the library folder `AndersonEdge/`, and the names of declarations are relative to the namespace `AndersonEdge`. References such as "3.2" are to the sections of this part.

Words used for the relation between a formula and its Lean form:

- *same*: the same statement, up to notation;
- *equivalent*: a different but equivalent formulation, possibly with other numerical constants;
- *stronger*, *weaker*, *narrower*: the Lean statement implies, or is implied by, the statement of the paper; a weaker or narrower form is always followed by the reason why it suffices;
- *split into parts*: several Lean theorems together give the statement;
- *definition*: the formula introduces a notation or a property, and the Lean object is a definition;
- *other route*: the Lean proof uses another statement at this place (Section 4);
- *no Lean statement*: the formula is a step inside a longer proof, or is not used.

## 1. What is proved in these sections

| result | proposition | theorem | file |
|---|---|---|---|
| the upper bound (P) at the edge, §§44–59 | `UpperStmt` | `upper_stmt` | `Assembly/MarkedDecay.lean` |
| the last periodic test at bounded shifted energy, §65.5 [ss:last-scale:5] | `LastTest` | `lastTest` | `Final/Last.lean` |
| the last periodic test at growing shifted energy, §66.3 [ss:growing:3] | `GrowTest` | `growTest` | `Final/Grow.lean` |
| the lower bound (L), used in §§68–70 | `LowerStmt` | `lower_holds` | `Assembly/Main.lean` |
| the bounds of the current used in §53 | `EdgeListsStmt` | `edgeLists_holds` | `Lists/WarmClosed.lean` |
| Theorem 2 [th:law], from §§67–70 | `LawTarget` | `law_holds` | `Public/Final.lean` |

These six theorems have no premises. The first five propositions also occur as premises inside the library, where a section uses the result of another one. The following theorems of the table in Section 2 have such a premise in their signature:

- `EdgeListsStmt`: `Incoming.current_short`, `Incoming.start_box`;
- `LastTest`, `GrowTest`, or both: `commonUpper_of`, `boundedUpper_of`, and most theorems of §§69–71 about the limiting kernel or the limiting law, for example `strip_correlator`, `volume_change`, `mesh_rate`, `limitLaw_mass_bounds`, `radius_intensity`, `inner_upper`, `condLaw_of`, `radius_between`;
- `UpperStmt`: `commonUpper_of`;
- `LowerStmt`: `acrossBounds_of_lower`, `law_inner`; and `AcrossBounds`, the conclusion of `acrossBounds_of_lower`: `inner_lower`;
- `upper_of_gates` takes `UpperStep` and `MarkedDecay`, which are proved as `upper_step` (`Assembly/LastStep.lean`) and `marked_decay` (`Assembly/MarkedDecay.lean`).

Each premise is one of the propositions proved above, or follows from one of them. The theorem `law_holds` puts the pieces together and has none of them.

The other hypotheses in the signatures of these sections are of three kinds: ranges of parameters; descriptions of the objects, such as the properties of a tile law, of a pinned tile or of a central shift; and estimates proved in an earlier section or at an earlier step, which a theorem takes as a record or as a named property. The main premises of the third kind, and the theorems that supply them inside the library, are:

| premise | in the signature of | supplied by |
|---|---|---|
| `LocalIncident` | `edge_inputs`, `near_inputs`, `early_removal` | `tile_initial` at the edge; `Well.near_incident`, through `near_tile_exists` (`Shift/ScreenMain.lean`), in §§60–65; `grow_tile_exists` (`Shift/GrowTile.lean`) in §66. For the tile law with the second mark, `mixed_incident` (`Shift/MeshProj.lean`) deduces it from the bound for the tile law without it |
| `ScreenBounds` | `screen_fourth` | `pinned_screen` |
| `Incoming.HasFourth` | `Incoming.start_box`, `Incoming.tile_gap` | the bounds of `pinned_screen`, in the proof of `tile_initial` |
| `TimeBounds` | `edge_inputs`, `near_inputs` | `tile_initial` at the edge; `near_start` and `terminal_bound`, through `timeBounds_of_start` (`Shift/ClockTools.lean`), in §65 |
| `Removal.Inputs` | `removal_decay` | `edge_inputs`, `near_inputs`, and `grow_inputs` (`Removal/TileInputs.lean`) in §66 |
| `Removal.Incident` | `weighted_transfer`, `initial_selected`, `moving_threshold`, `active_aperture`, `prefix_compare` | `incident_of_angular` (`Removal/Recursion.lean`), from `Removal.Inputs` |
| `StageHyp` | `moving_energy`, `offset_select`, `spatial_rows`, `spatial_inputs`, `halving_step` | the proof of `removal_decay` (`Removal/Decay.lean`), from `Removal.Inputs` |
| `FeedbackInputs` | `feedback` | the proofs of `edge_complete` and `closing`, from the decay of the energy, the aperture of the probes, `LocalIncident` and `strip_bounds` |
| `NearPar.Inhabited`, `NearPar.Good` | `startEnergy_step`, `recursion_bound`, `near_start` | `near_tile_exists`, in the proof of `near_decay` (`Shift/NearDecay.lean`) |
| `NearPar.Bound` at the lower level | `startEnergy_step` | the induction in `recursion_bound` |
| `IsGoodTile` | `closing` | `near_decay` in §65; `grow_tile_exists` in §66 |
| `ProxyBlock` | `mesh_return` | `near_block`, `grow_block` |
| `LowerGood`, or `LowerRoot` for its solution | `lower_square`, `coarse_square`, `imag_row_null` | `lower_holds`, outside an event of small probability |
| `HostRow` | `lowerDensity`, `smallRadius`, `near_root_prob` | `hostStmt_of_lower` (`Across/Host.lean`), from `LowerStmt` |
| `StripTail` | `volume_deriv` | `strip_far` in `volume_change`; `strip_support` in `fixed_pair` |
| `SampleInputs` | `stateMean_bounds`, `count_compare` | `sample_full`, `sample_strip` (`Public/Sample.lean`), from the propositions above |
| `SampleWindow` | `sample_mean`, `sample_fraction` | `window_log`, `window_bounded`, `window_edge` (`Public/Sample.lean`), from `sample_full` or `sample_strip` |
| `CondBounds` | `condCurve_dist`, `condMean_near` | `sample_bounds` (`Cond/Output.lean`), from `SampleWindow` |

A deterministic theorem about one sample can also assume the properties that define a good event, for example `BareGood` in `row_tail`; the probability of that event is bounded in `bareGood_prob`. Some premises are written as a formula and not as a record, such as the box excess in `halving_step` (3.1).

## 2. The table

### §44 Removal of the marks: the initial experiment

| paper | Lean | file | relation |
|---|---|---|---|
| (44.1) [eq:A2], the marked tile law | `Tile.law`, `IsPitch` | `Removal/TileLaw.lean`, `Removal/TileInputs.lean` | definition; the reference torus consists of `m²` tiles of the pitch `P_*`, with `m = ⌈e^{C_N K}/P_*⌉` |
| §44.2, the comparison law `F_c` | `IsCentralShift`, `partialShift_isCentralShift` | `Removal/CentralShift.lean` | other route: the statements hold for every law of a class of central shifts, and the total shift of a finite number of pieces is shown to belong to it (4.1) |
| Proposition 27 [pr:initial] | `tile_initial` | `Removal/Initial.lean` | equivalent for the bounds, stronger in the order: one tile law serves every comparison law of the class and every number `n ≥ 1` of pieces. The tile law is given by its properties, not by its construction (3.5). In the statement the `o(P)` is an arbitrary `η ∈ (0, 1/2]` |
| (44.2) [eq:A3] | `LocalIncident`, `pinned_incident` | `Removal/Experiment.lean`, `Incident/Main.lean` | equivalent; it holds for almost every exterior where the paper says every (3.5) |
| (44.3) [eq:A4] | `TimeBounds`, `screen_fourth` | `Removal/Experiment.lean`, `Screen/Main.lean` | equivalent, distances in units of the contact torus |
| (44.4) [eq:A5] | `Incoming.start_box` | `Incoming/BoxMean.lean` | equivalent; `C_in` and `C_box` are chosen before `C_N` |
| (44.5) [eq:A6] | `tile_terminal`, `edge_terminal` | `Removal/Terminal.lean` | stronger: every tile law without second mark, every `n ≥ 1`, explicit constant |
| The hypotheses of §§54–56 collected in one record | `Removal.Inputs`, `edge_inputs` | `Removal/Inputs.lean`, `Removal/TileInputs.lean` | definition, and the theorem that the experiment of §44 satisfies it |

### §45 The packet

| paper | Lean | file | relation |
|---|---|---|---|
| (45.1) [eq:P41], (45.2) [eq:P42] | `Packet.packet_law`, `Packet.packet_rotated` | `Packet/Main.lean` | equivalent; before the rotation the constants are `3/4` and `u⁶/2`, which leaves room for it. The exponent of the density is the one of the paper; after smoothing and restriction the bound used is `e^{u^{17/20}}` (3.3) |
| The field and the witness of (45.2) | `Packet.FormOK`, `Packet.BackgroundOK`, `Packet.IsWitness` | `Packet/Forms.lean` | definition; the witness exists for almost every field and is not a random variable |
| (45.3) [eq:P43] | `Annular.mean_main` | `Annular/Mean.lean` | same at `γ = 1`, for `0 ≤ d ≤ 4`; the parameter `γ` also covers the counterterm of §21 |
| (45.4) [eq:P44] | `Annular.periodic_background`, `Annular.background_rate'`, `Packet.background_prob` | `Annular/Packet.lean`, `Packet/Background.lean` | stronger: explicit probability of failure; the three local norms are bounded on balls of radius one |
| (45.5) [eq:P46] | `Annular.conj_identity` | `Annular/Conjugate.lean` | stronger: a pointwise identity for every solution of the corrector equation |
| (45.6) [eq:P47] | `Packet.profile_bounds`, `Packet.profile_mass` | `Packet/Profile.lean` | equivalent; the profile is defined on all of `ℤ²` |
| (45.7) [eq:P48], (45.8) [eq:P49] | `Packet.saddle_solve`, `Packet.saddle_fixed`, `Packet.packet_solve` | `Packet/Saddle.lean`, `Packet/Solve.lean` | equivalent, for abstract weights and potentials; the solution is unique |
| (45.9) [eq:P50] | `Packet.adaptOut`, `Packet.adaptive_density` | `Packet/Adaptive.lean` | stronger: arbitrary measurable controls, explicit constants |

### §46 The exposure of the marks

| paper | Lean | file | relation |
|---|---|---|---|
| (46.1) [eq:P35], (46.2) [eq:P36] | `markLaw`, `IsRealization`, `pinned_realization` | `Exposure/Main.lean` | stronger: for every comparison law of the class; displacement `p² e^{ηP}` |
| The map used in §53 | `Incoming.markMap`, `Incoming.markMap_ok` | `Incoming/MarkMap.lean` | definition, and the bounds of (46.2) for it |
| (46.3) [eq:P37], (46.4) [eq:P38] | `Exposure.IsCircle`, `Exposure.circle_rep` | `Exposure/Circle.lean` | equivalent; the good set of pairs is a Borel set, chosen by measurability (4.4) |
| (46.5) [eq:P39] | `Exposure.interp_accuracy`, `Exposure.interp_negative`, `pinned_interp` | `Exposure/Approx.lean`, `Exposure/Positive.lean`, `Exposure/Main.lean` | equivalent |
| (46.6) [eq:P40] | `Exposure.circle_jet`, `Exposure.semi_jet` | `Exposure/Approx.lean`, `Exposure/Semigroup.lean` | equivalent |

### §47 The incident average

| paper | Lean | file | relation |
|---|---|---|---|
| (47.1) [eq:P51] | `pinned_incident`, `Well.incident_of_pins` | `Incident/Main.lean`, `Well/Incident.lean` | equivalent; the additive error is `e^{-Du}`, and the exterior is any symmetric matrix `Z` with a source `g` such that `g g* ≤ -Im Z` |
| (47.2) [eq:P52] | `IsCentralShift`, `Incident.old_shift_le` | `Removal/CentralShift.lean`, `Incident/Defect.lean` | definition; the estimate has one more term, which vanishes in the choice of the scales (3.3) |
| (47.3) [eq:P53] | `Incident.column_fine`, `Incident.column_literal` | `Incident/Column.lean` | weaker: the `H¹` bound of the leading column and the vanishing of the coefficients off `D₀` are used in the proof and are not in the statement (3.3) |
| (47.4) [eq:P54], (47.5) [eq:P55] | `Incident.pin_relations`, `Incident.pinData_of_relations`, `Incident.PinData` | `Incident/Ideal.lean`, `Incident/Scalar.lean` | stronger, for abstract matrices with explicit constants |
| (47.6) [eq:P56] | `Incident.incident_scalar` | `Incident/Scalar.lean` | weaker in one point: the data of the pins are required at every point, not only where the response is small (3.3) |
| (47.7) [eq:P57], (47.8) [eq:P58] | `Incident.pin_bounds` | `Incident/Minors.lean` | equivalent; one constant for the absolute mass and the relative error |

### §48 Fractional moments with pins

| paper | Lean | file | relation |
|---|---|---|---|
| (48.1) [eq:P59] | `Pins.ratio_shift` | `Pins/Scalar.lean` | stronger: the constants are written |
| (48.2) [eq:P60] | `Pins.inverse_moment`, `Pins.product_lower` | `Pins/Scalar.lean` | stronger for the inverse moment, all `0 < s < 1`; the bound for the logarithm is not used (4.6) |
| (48.3) [eq:P61], (48.4) [eq:P62] | `Pins.pair_moment`, `Pins.array_pair_moment`, `Pins.pair_shifted`, `Pins.pair_sparse` | `Pins/PairMoment.lean`, `Pins/ArrayMoment.lean` | equivalent, with `1 - s = r^{-0.155}` in the use |
| (48.5) [eq:P63] | `Pins.signed_two`, `Pins.phase_identity` | `Pins/Signed.lean` | equivalent up to a numerical constant |
| (48.6) [eq:P64] | `Pins.signed_pair_moment`, `Pins.array_signed_pair` | `Pins/SignedPair.lean`, `Pins/ArrayMoment.lean` | stronger: every symmetric matrix of positive height; the `e^{o(P)}` is an explicit factor |

### §49 Readings

| paper | Lean | file | relation |
|---|---|---|---|
| (49.1) [eq:P65] | `Readings.GuardOK`, `Readings.guard_tail` | `Readings/Guard.lean` | stronger: every scale between the mesh and one |
| (49.2) [eq:P66] | `Readings.IsReading`, `Readings.columns_family` | `Readings/Patch.lean`, `Readings/Column.lean` | equivalent; the smallness of the form is a parameter `θ`, and `θ √(1 + log(ρ/h))` is assumed to be small (3.1) |
| (49.3) [eq:P67] | `Readings.substitution_identity`, `Readings.substitution_det`, `Screen.exists_readings` | `Readings/Substitution.lean`, `Screen/Adapter.lean` | split into parts: the identity and the determinant for abstract matrices, and the columns that satisfy its assumptions |
| (49.4) [eq:P68] | `Readings.interior_bound`, `Readings.exists_lifts`, `Layers.fine_collar` | `Readings/Reconstruct.lean`, `Readings/Coercive.lean`, `Layers/FinePath.lean` | stronger: every distance, for an arbitrary patch |
| (49.5) [eq:P69] | `Readings.full_entry`, `Readings.entry_power`, `Readings.entry_literal` | `Readings/Entry.lean`, `Readings/Square.lean` | stronger: the logarithm `(2π)⁻¹ log(b/(d+ρ))` is in the statement |

### §50 Propagation through one layer

| paper | Lean | file | relation |
|---|---|---|---|
| (50.1) [eq:P70] | `Layers.layer_failure`, `Layers.array_failure` | `Layers/Telescope.lean`, `Layers/Array.lean` | stronger: failure at most `2 B^{-m/2}` for every increasing sequence of layers |
| (50.2) [eq:P71] | `Pins.det_passive` | `Pins/Response.lean` | equivalent; the power of the determinant bound is the number of the points |
| (50.3) [eq:P72] | `Layers.hop_entry` | `Layers/Hop.lean` | equivalent; other proof (4.6) |
| (50.4) [eq:P73] | `Layers.hop_last`, `Layers.fine_last`, `Layers.literal_last` | `Layers/Hop.lean`, `Layers/FinePath.lean`, `Layers/LiteralPath.lean` | equivalent, in the two regimes of the mesh |
| (50.5) [eq:P74] | `Layers.layer_drive` | `Layers/Compare.lean` | equivalent: `e^{o(P)}` is `exp(η r^{0.9})` for every `η > 0` |
| (50.6) [eq:P75] | `Layers.layer_transfer`, `Screen.reading_transfer` | `Layers/Main.lean`, `Screen/Transfer.lean` | equivalent, for every source |

### §51 The screen

| paper | Lean | file | relation |
|---|---|---|---|
| Lemma 28 [lem:screen], (51.1) [eq:P76], (51.2) [eq:P77] | `pinned_screen`, `ScreenBounds`, `screen_moment`, `screen_farPower` | `Screen/Main.lean`, `Screen/Basic.lean` | narrower for (51.1): the sides are those of §44, with `C_N ≥ 500` (3.2); same for (51.2). Stronger otherwise: every comparison law, and the profile over the layers is part of the conclusion |
| (51.3) [eq:P78] | `start_cap`, `mask_cap`, `Screen.mark_cap`, `Screen.inverse_cap` | `Removal/Caps.lean`, `Screen/TileSplit.lean`, `Screen/Caps.lean` | stronger: numerical constant and the number of sites written |
| (51.4) [eq:P79] | `Screen.screen_current`, `Screen.layer_step` | `Screen/Step.lean`, `Screen/Layers.lean` | equivalent; the loss in the use is `e^{(2+η)P}` for every `η > 0` |
| The decay over the layers, §51.4 | `Screen.layer_decay` | `Screen/Layers.lean` | stronger: any number of layers, additive error not multiplied by it |

### §52 The current with marks

| paper | Lean | file | relation |
|---|---|---|---|
| (52.2) [eq:G15], (52.3) [eq:G16] | `Current.edge_drift` | `Current/EdgeDrift.lean` | other route: the bounds that the drift needs, at the point `z = -i` and from tests at one state (4.2) |
| §52.5, the conclusion | `Current.edge_joint`, `Current.edge_energy`, `Current.edge_stopped` | `Current/EdgeJoint.lean`, `Current/EdgeEnergy.lean`, `Current/EdgeStopped.lean` | equivalent to the use: `E 1_𝒢 E₂(t_f) ≤ C u L²` on a finite time grid |
| (52.1) [eq:G14], (52.4) [eq:G17] to (52.11) [eq:G24] | none | none | no Lean statement (4.2) |

### §53 The bounds at time zero

| paper | Lean | file | relation |
|---|---|---|---|
| (53.1) [eq:G106] | `Incoming.HasFourth` | `Incoming/TileGap.lean` | definition; a premise of §53.4 supplied by Lemma 28 |
| (53.2) [eq:G107] | `Incoming.cell_transfer`, `Incoming.moment_transfer` | `Incoming/Absorb.lean` | equivalent in the use: the passage of the two tests from real `z` to `z = -i` with a factor `1 + θ`; the two identities are inside the proofs |
| (53.3) [eq:G108] | `Current.scatter_of_stopped`, `Incoming.current_short` | `Current/EdgeStopped.lean`, `Incoming/CurrentShort.lean` | equivalent up to a constant, for every admissible map of the marks; the distance is the maximum distance |
| (53.4) [eq:G109] | `Incoming.tile_mass` | `Incoming/TileMass.lean` | other route: a bound `C u³` per site for the sum over all modes (4.3) |
| (53.5) [eq:G110] | `Incoming.start_box`, `Incoming.boxSide` | `Incoming/BoxMean.lean`, `Incoming/Scales.lean` | same, for every pinned tile and every comparison law |

### §54 The clock of the removal

| paper | Lean | file | relation |
|---|---|---|---|
| Proposition 29 [pr:decay], (54.1) [eq:finish] | `removal_decay`, `edge_decay_tile` | `Removal/Decay.lean`, `Removal/EdgeInputs.lean` | stronger: every experiment that satisfies the hypotheses, every `C_N ≥ C_{N,0}`, and the threshold for the number of copies does not depend on the law |
| (54.2) [eq:C1] | `Removal.Incident` | `Removal/Basic.lean` | definition; angular factor `K^{-401} + N^{-2}` instead of `K^{-400}`, and the quantities `m_i` do not occur (3.3) |
| (54.3) [eq:C3] | `weighted_transfer` | `Removal/Transfer.lean` | one half: the differential inequality for both quantities, the integrated bound for `𝓡` (3.5) |
| (54.4) [eq:C9] | `moving_threshold` | `Removal/ThresholdBound.lean` | stronger in the parameters (`C₀`, `C₁`, `C₃` and the power of the error are free); the constant `C₂` is at least a constant that exists, where the paper takes a number |
| (54.5) [eq:C10] | `initial_selected` | `Removal/InitialSelected.lean` | stronger: the three error terms are written; not uniform in the scales (3.4) |

### §55 Entropy

| paper | Lean | file | relation |
|---|---|---|---|
| (55.1) [eq:C11] | `active_aperture`, `prefix_compare` | `Removal/ApertureActive.lean`, `Removal/ApertureCompare.lean` | equivalent; the term `√(K e^{2K})/R_k` is kept as the initial difference that it bounds |
| (55.2) [eq:C12] | `entropy_link` | `Removal/EntropyLink.lean` | stronger; assumes `A ≥ 1`, `T ≥ 2` and a small residual `τ ≤ e^{-2T}` (3.1) |
| (55.3) [eq:C13] | `clip_weak` | `Removal/ClipWeak.lean` | stronger; the same assumptions |

### §56 The halving step

| paper | Lean | file | relation |
|---|---|---|---|
| (56.1) [eq:C16] | `halving_step` | `Removal/Halving.lean` | stronger in the parameters: any earlier index and any earlier level; the box excess is a premise (3.1) |
| (56.2) [eq:C17] | none | none | no Lean statement of its own; it is the first step of the proof of `halving_step` |
| (56.3) [eq:C18] | `moving_energy` | `Removal/MovingEnergyStep.lean` | equivalent, on the time grid, with the error `𝓑^{-8} + η` for every `η > 0`; the threshold for the number of copies is chosen after the scales and `η` (3.4) |
| The grid inequality behind (56.3) [eq:C18] | `movingEnergy_grid` | `Removal/MovingEnergy.lean` | conditional: it assumes the drift bound of the smoothed sphere test, the lower bound of the profile derivative and the centroid comparison. The proof of `moving_energy` supplies all three |
| (56.4) [eq:C19], (56.5) [eq:C20] | `offset_select` | `Removal/OffsetSelect.lean` | weaker in the constants: `𝓕 ≥ 𝓑^{-4}` instead of `B_*^{-3}`, `G₀` above a constant that exists (3.1, 3.3) |
| (56.6) [eq:C21] | `spatial_rows`, `spatial_inputs` | `Removal/SpatialRows.lean`, `Removal/SpatialStepInputs.lean` | equivalent; the `o_n(1)` is absorbed in explicit powers `𝓑^{-5}`, `𝓑^{-10}` |
| §56.5, the iteration | `advance_sum` | `Removal/Recursion.lean` | equivalent; the sum over the stages has explicit constants |

### §57 Two probes and masks

| paper | Lean | file | relation |
|---|---|---|---|
| (57.1) [eq:C27] | `mask_cap` | `Removal/Caps.lean` | weaker: the probability is averaged over the statuses, the clocks and the shifts, with a numerical constant (3.3) |
| (57.2) [eq:C30], (57.3) [eq:C31] | `FeedbackInputs`, `StripBounds`, `strip_bounds` | `Removal/Masked.lean`, `Removal/Strip.lean` | same exponents; premises of `feedback`, supplied by Lemma 30 |

### §58 The retained annulus

| paper | Lean | file | relation |
|---|---|---|---|
| Lemma 30 [lem:strip], (58.1) [eq:C41] | `strip_norm`, `strip_Good`, `strip_Key`, `strip_bounds` | `Removal/Strip.lean` | split into parts: a deterministic statement on a good event, and the probability of that event; together equivalent |
| (58.2) [eq:C42], (58.3) [eq:C43] | none | none | no Lean statement of their own; steps of the proofs in the same file |

### §59 The Gaussian field: Proposition (P)

| paper | Lean | file | relation |
|---|---|---|---|
| (59.1) [eq:C33] to (59.4) [eq:C36] | none | none | no Lean statement of their own; steps of the proof of `feedback` |
| (59.5) [eq:C37] | `feedback`, `edge_complete`, `edge_return`, `MarkedDecay`, `marked_decay` | `Removal/Masked.lean`, `Removal/EdgeInputs.lean`, `Removal/EdgeReturn.lean`, `Assembly/Upper.lean`, `Assembly/MarkedDecay.lean` | equivalent; every power `B₀ ≥ 1`. In `MarkedDecay` the side is some even `N` with `e^{C_N K} ≤ N ≤ 2 e^{C_N K}` (3.2) |
| (59.6) [eq:C38], (59.7) [eq:C39] | `green_of_probe` | `Assembly/ProbeGreen.lean` | equivalent for (59.7), with the exponent `1/8` and `B₀ = 100`; (59.6) is inside the proof |
| The conclusion of §59.3 | `last_step`, `upper_of_gates`, `upper_stmt` | `Assembly/LastStep.lean`, `Assembly/Upper.lean`, `Assembly/MarkedDecay.lean` | same: the upper bound (P) for the edge, `UpperStmt` |

### §60 A tile at bounded shifted energy

| paper | Lean | file | relation |
|---|---|---|---|
| (60.1) [disp:well:1] | `Well.crude_form`, `FormGood` | `Well/Crude.lean`, `Shift/TileForms.lean` | stronger: absolute constant, one event for all `ε` |
| (60.2) [disp:well:2] | `Well.sup_le_side` | `Well/Crude.lean` | equivalent |
| §60.2, the well | `Well.trial_estimates`, `Well.trial_site`, `Well.isWell_prob` | `Well/Site.lean`, `Well/Event.lean` | equivalent; the event is given by the two bounds that are used, and contains the event of the paper |
| §60.3, the density of the shift | `Well.well_law`, `Well.slice_prob`, `Well.translate_select` | `Well/Law.lean`, `Well/Slice.lean` | equivalent; other proof (4.7) |
| §60.4, pins and the incident average | `Well.near_column`, `Well.small_response`, `Well.near_incident`, `Well.near_pins_exist` | `Well/Column.lean`, `Well/Incident.lean`, `Well/Assembly.lean`, `Well/Tile.lean` | equivalent for the result; weaker powers in two auxiliary bounds (3.3) |

### §61 The screen at bounded shifted energy

| paper | Lean | file | relation |
|---|---|---|---|
| (61.1) [disp:screencheck:1] | `near_screen`, `LayerScreen`, `unit_layer`, `unit_moment`, `unit_probes` | `Shift/ScreenMain.lean`, `Removal/Start.lean`, `Shift/ScreenUnits.lean` | split into parts: a profile over the layers with loss `e^{(2+η)P}`, and its three uses; for the pure law and one precision only (3.2, 3.5) |
| §61.4, removal of the probes | `probe_entry`, `bare_entries`, `bare_exp` | `Shift/TwoProbe.lean` | equivalent, with explicit constants |

### §62 Two meshes

| paper | Lean | file | relation |
|---|---|---|---|
| (62.1) [disp:point-bridge:1] | `contactInv_compare` | `Shift/PointCompare.lean` | stronger: any two meshes in a logarithmic range, any power of the error |
| (62.2) [disp:point-bridge:2] | `point_identity`, `point_split`, `disk_middle`, `regular_compare` | `Shift/PointSplit.lean`, `Shift/DiskCompare.lean`, `Shift/PointCompare.lean` | stronger: an exact identity on the event of the form bound, and an explicit error |
| (62.3) [disp:point-bridge:3] | `start_mesh_compare`, `flagEnergy_le`, `scatOf_compare` | `Shift/MeshCompare.lean`, `Shift/ScatAlgebra.lean` | equivalent, by the index of the contact |

### §63 Localization of the initial energy

| paper | Lean | file | relation |
|---|---|---|---|
| (63.1) [disp:localize:1] | `StepT.screen_le`, `bareGood_prob` | `Shift/StepTools.lean`, `Shift/BareEvent.lean` | a premise of `localize`, supplied from the layer profile |
| (63.2) [disp:localize:2] | `Tile.withLate`, `coupleLaw` | `Shift/LateTile.lean`, `Shift/TileCouple.lean` | equivalent; one product law of the mixed sample, the fillings and the pure sample instead of conditional kernels |
| (63.3) [disp:localize:3] | `localize`, `locError` | `Shift/Localize.lean`, `Shift/LateTile.lean` | stronger: the parameters are free, and either torus may be the larger one |
| (63.4) [disp:localize:4] | `BareGood`, `agree_column`, `row_tail` | `Shift/BareEvent.lean`, `Shift/ClearRow.lean`, `Shift/RowEnergy.lean` | equivalent, with explicit exponents |
| §63.4, the variance | `dep_sum_le` | `Shift/LocalVar.lean` | stronger: a covariance estimate that needs only that few pairs are dependent |

### §64 The recursion over the energy

| paper | Lean | file | relation |
|---|---|---|---|
| (64.1) [disp:recursion:1] | `startEnergy_step` | `Shift/Recursion.lean` | equivalent, for every good tile and every comparison law |
| (64.2) [disp:recursion:2] | `Tile.law`, `Tile.mixed`, `mixed_isTileLaw` | `Removal/TileLaw.lean`, `Shift/MeshProj.lean` | definition; the second mark is part of the tile law |
| (64.3) [disp:recursion:3] | `early_removal` | `Removal/EarlyRemoval.lean` | stronger: a finite number of pieces and explicit errors |
| (64.4) [disp:recursion:4] | `recursion_bound` | `Shift/Recursion.lean` | equivalent, with the majorant `B(2 - 1/k)` in place of a supremum |
| (64.5) [disp:recursion:5] | `near_start`, `near_inputs` | `Shift/Recursion.lean`, `Removal/TileInputs.lean` | same bounds; the fourth moment is at most `e^{2k}` (3.3) |

### §65 The last scale

| paper | Lean | file | relation |
|---|---|---|---|
| (65.1) [disp:last-scale:1] | `local_poisson` | `Shift/PointBound.lean` | special case: the untilted square of radius one with a real exterior and nonnegative absorption (3.2) |
| (65.2) [disp:last-scale:2] | none | none | no Lean statement of its own; it is a step of the proof of `local_poisson` |
| (65.3) [disp:last-scale:3] | `terminal_bound` | `Shift/PointBound.lean` | equivalent, with constant one for large `k` |
| (65.4) [disp:last-scale:4] | `closing`, `near_complete`, `gauss_half` | `Shift/Closing.lean`, `Shift/NearDecay.lean`, `Final/Gauss.lean` | equivalent |
| §65.4, points and blocks | `point_bound`, `near_block` | `Final/Point.lean`, `Final/Last.lean` | stronger: every `b ≥ 10`, failure at most `N^{-b}`, any sets of at most `9 q²` sites |
| §65.5, the periodic test | `LastTest`, `lastTest`, `mesh_return` | `Join/Premise.lean`, `Final/Last.lean`, `Final/Mesh.lean` | weaker than the text, sufficient: some period in a bounded range and the power `40` (3.3) |

### §66 Growing shifted energy

| paper | Lean | file | relation |
|---|---|---|---|
| (66.1) [disp:growing:1] | `grow_block`, `growPeriod`, `GrowTest`, `growTest` | `Final/Grow.lean`, `Join/Premise.lean` | equivalent in the use: the block bound, and the periodic test that §67 takes from it |
| (66.2) [disp:growing:2] | `inner_upper`, `common_tail` | `Sides/Main.lean`, `Period/Common.lean` | the tail is stated where it is used, for the limiting law and for every common window |
| (66.3) [disp:growing:3] | `Annular.mean_main'`, `Annular.background_rate'` | `Annular/Mean.lean`, `Annular/Packet.lean` | equivalent: the mean of the counterterm for a distance to the edge of either sign, and the background built with it |
| (66.4) [disp:growing:4] | `Tile.law`, `Tile.mixed` | `Removal/TileLaw.lean`, `Shift/MeshProj.lean` | definition, as (64.2) |
| §66.2, the initial energy | `grow_mean`, `early_unit_tile` | `Shift/GrowMean.lean`, `Shift/GrowEarly.lean` | stronger: every tile with these parameters and every comparison law |
| §66.3 | `grow_start`, `grow_complete`, `grow_column` | `Shift/GrowStart.lean`, `Shift/GrowDecay.lean`, `Shift/GrowIncident.lean` | equivalent, the bound at time zero is `(3 C_in + 1) u` |

### §67 One estimate for both ranges

| paper | Lean | file | relation |
|---|---|---|---|
| (67.1) [eq:commonblock] | `CommonBounds`, `common_pairs` | `Join/Window.lean`, `Period/Common.lean` | weaker: for pairs of sites, not of blocks (3.5) |
| (67.2) [eq:commonupper] | `CommonBounds`, `common_radius`, `common_tail`, `common_localized`, `window_outputs` | `Join/Window.lean`, `Period/Common.lean` | equivalent; pure point spectrum and an upper bound for the density are part of the output |
| The conclusion for the strip and for bounded energies | `CommonUpperStmt`, `commonUpper_of`, `BoundedUpperStmt`, `boundedUpper_of`, `tail_scales` | `Join/Strip.lean`, `Join/Bounded.lean`, `Join/Scales.lean` | equivalent, with the order of the constants written |

### §68 Lower bounds across the two meshes

| paper | Lean | file | relation |
|---|---|---|---|
| (68.1) [eq:hybridmesh] | `refMesh`, `ref_host` | `Assembly/UseLower.lean` | definition, and the parameters of the lower bound (L) at this mesh |
| (68.2) [disp:lower:1] | `SquareBound`, `squareBound_iff`, `lower_square`, `coarse_square`, `square_move`, `FineGood` | `Across/Events.lean`, `Assembly/UseLower.lean`, `Across/Coarse.lean`, `Across/Move.lean` | split into parts: the bound on the reference mesh with explicit constants, and its transfer to the fine mesh |
| (68.3) [disp:lower:2] | `NearNull`, `imag_row_null`, `null_move` | `Across/Events.lean`, `Across/Row.lean`, `Across/Move.lean` | equivalent; the vector is chosen on an event, without measurability |
| (68.4) [disp:lower:3] | `cutoff_comm_le`, `cutoff_comm_corrected` | `Across/Cutoff.lean` | stronger: every width of the cutoff |
| (68.5) [disp:lower:4] | `NearRoot`, `near_root_prob` | `Across/Root.lean`, `Across/RootFind.lean` | stronger: all corrections at once |
| (68.6) [disp:lower:5] | `LowerDensityAt`, `lowerDensity` | `Across/Lower.lean` | equivalent; the side of the torus is at least `3 e^{6c(u+1)}/λ` (3.1) |
| (68.7) [disp:lower:6] | `small_square` | `Across/Square.lean` | stronger: every function that satisfies the equation in the square |
| (68.8) [disp:lower:7] | `SmallRadiusAt`, `SmallRatioAt`, `AcrossBounds`, `acrossBounds_of_lower`, `smallRadius`, `smallRadiusBound` | `Radius/Window.lean`, `Across/Main.lean`, `Across/Cells.lean`, `Public/Main.lean` | equivalent, with the same condition on the side; `smallRadiusBound` has no premise |

### §69 The scaling limit

| paper | Lean | file | relation |
|---|---|---|---|
| (69.1) [disp:limit:1] | `limitLaw_mass_bounds` | `Scaling/Density.lean` | stronger: the upper bound is `1/(4π)`, and the density is smooth |
| (69.2) [disp:limit:2] | `radius_intensity` | `Invert/Main.lean` | equivalent, with one family `m_v` for both edges |
| §69.2, the gap estimate | `gap_fact`, `gap_linear` | `Gap/Main.lean` | stronger: a free error parameter and a deterministic diagonal; the bound is linear in the size of the gap |
| (69.3) [disp:limit:3] | `strip_correlator`, `strip_far`, `strip_support`, `outer_pairs` | `Strip/Main.lean`, `Strip/Outer.lean` | equivalent; `strip_support` has the error `C e^{-D√R}` (3.3) |
| (69.4) [disp:limit:4] | `kernelNu`, `lintegral_kernelNu`, `curveKernel`, `curveKernel_spec`, `kernelMean_deriv` | `Curve/Field.lean`, `Curve/Kernel.lean`, `Curve/Smooth.lean` | equivalent; for every Borel weight in the energy |
| (69.5) [disp:limit:5] | `volume_change`, `volume_chain`, `volume_deriv`, `blDist`, `limitKernel_spec` | `Volume/Change.lean`, `Volume/Distance.lean`, `Volume/Limit.lean` | stronger: both edges, every order of the energy derivative; the kernel of the plane is the limit over all periods |
| (69.6) [disp:limit:6] | `mesh_rate`, `mesh_rate_plane`, `limitLaw`, `limitLaw_rate`, `limitLaw_rate_plane`, `limitLaw_near` | `Remesh/Rate.lean`, `Scaling/Law.lean`, `Invert/Limit.lean` | stronger, as (69.5) |
| (69.7) [disp:limit:7] | `flatSet`, `flat_mass`, `flat_step`, `reference_torus` | `Invert/Flat.lean`, `Invert/Plateau.lean`, `Invert/Step.lean`, `Invert/Law.lean` | equivalent; stated relative to the mass, for every side in `[R/2, 4R]` |
| (69.8) [disp:limit:8] | `inner_lower`, `inner_upper`, `outer_radius`, `law_inner`, `law_outer` | `Sides/Main.lean` | equivalent; the two ends of the first line are two theorems, and the second line has an exponential rate |
| The law of the limiting radius | `radiusLaw`, `radius_law` | `Invert/Radius.lean`, `Invert/Law.lean` | definition, and its identification with the limit |

### §70 The conditional law

| paper | Lean | file | relation |
|---|---|---|---|
| (70.1) [disp:conditional:1] | `sample_mean`, `condCurve_dist`, `condMean_near`, `frac_deviation` | `Cond/Output.lean`, `Public/Radius.lean`, `Cond/Fraction.lean` | equivalent; multiplied by the probability that there is a state, and as a quotient |
| (70.2) [disp:conditional:2] | `sample_fraction`, `frac_two` | `Cond/Output.lean`, `Cond/Fraction.lean` | stronger: error `s^{-20d}` |
| (70.3) [disp:conditional:3] | `pair_bound` | `Cond/Pair.lean` | stronger: every Borel subset of the window, both edges; `P = 34`, `a ≥ 20` |
| (70.4) [disp:conditional:4] | `stateMean_bounds` | `Cond/Mean.lean` | equivalent, for Borel sets |
| (70.5) [disp:conditional:5] | `count_compare` | `Cond/Compare.lean` | stronger: a measurable bound for the unmatched states on both sides and for every sum of a curve test |
| §70.4, the conclusion | `reference_pair`, `mix_invert`, `condLaw_of` | `Cond/Reference.lean`, `Public/Radius.lean` | equivalent; two comparisons of finite measures instead of couplings |

### §71 The support of the limiting radius

| paper | Lean | file | relation |
|---|---|---|---|
| (71.1) [disp:support:1] | `radius_between` | `Support/Main.lean` | same |
| (71.2) [disp:support:2] | `fixed_double`, `fixed_pair` | `Support/Fixed.lean` | other route: two tori, the second along doubled periods, with the same error `C e^{-√s}`; the plane is not used |
| (71.3) [disp:support:3] | `FormClose`, `LatGauge`, `local_event`, `local_event_torus` | `Form/Weight.lean`, `Support/Gauge.lean`, `Support/Local.lean` | equivalent; one scalar serves all squares of bounded size |
| §71.4 | `kernel_lower`, `trial_average`, `centred_prob` | `Support/Main.lean`, `Support/Average.lean` | equivalent for the use; a lower bound for the mass of the kernel |

## 3. Where the Lean form differs

The first five sections list the statements that are weaker in form than the text of the paper, by the kind of the difference. Section 3.6 summarizes the remaining differences, which are equivalent or stronger forms, section by section. All of them are internal statements. The theorems of Section 1 are deduced from them inside the library, so each weaker form is enough at the place where it is used.

### 3.1 Added hypothesis

The public statement is not affected, because every added hypothesis is proved at the place where the theorem is applied.

| paper | Lean form | why it suffices |
|---|---|---|
| (49.2) [eq:P66] | `Readings.columns_family` assumes that `θ √(1 + log(ρ/h))` is small, with free `θ`, `h`, `ρ` | the values of the paper satisfy it; for large `u` the product tends to zero |
| §47.4 [sub:incident-4], passage to the pinned map | the matrix with the pinned literal potential is assumed to be invertible, because in Lean the inverse of a singular matrix is zero | invertibility holds almost surely, and `Well.small_response` supplies it |
| §54.5 [sub:clock-5], (54.4) [eq:C9], (54.5) [eq:C10] | the event is jointly measurable in the centre and the sample; `T > 2` | the events used in §§55, 56 are jointly measurable, and `T` is large there |
| §54.2 [sub:clock-2], (54.3) [eq:C3]; §54.5 [sub:clock-5] | the pointwise drift estimates, among them the differential inequality in `weighted_transfer`, assume the record `PhysAdm` (`Removal/SphereDrift.lean`); it asks that the matrix whose inverse defines the state stays invertible after every set of closures and shifts, which the paper assumes tacitly | the integrated bound in `weighted_transfer`, `initial_selected` and `moving_threshold` do not assume it. If the matrix is invertible for every set of closures and shifts, the pointwise estimate applies; if it is singular for one of them, it is singular for all, the state is then the identity by convention, and the pointwise estimate is trivial |
| (54.4) [eq:C9] | the constant `C₂` is at least a constant `C_{2,0}` that exists; the paper takes `C₂ = 100` | the powers of `𝓑` in §56 are chosen after it |
| (55.1) [eq:C11] | the width `D` satisfies `(log 𝓑)² log K ≤ D ≤ K`; the comparison `prefix_compare` assumes `T > 2` and `τ ≤ e^{-2T}` | the widths of §56 lie in this range |
| (55.2) [eq:C12], (55.3) [eq:C13] | `A ≥ 1`, `T ≥ 2`, `0 < τ ≤ e^{-2T}`, `c < C₀`, `0 < β ≤ (log 2)/2` (for (55.3) half of it) | these are the parameters of §56 |
| (56.1) [eq:C16] | the bounds of the energy and of the box excess, `≤ 𝓑^{-15}`, are premises | the iteration supplies them from (44.4) [eq:A5] |
| (56.4) [eq:C19], (56.5) [eq:C20] | the power `G₀` is at least `max(500, C_{2,0})`; the paper allows every `G₀ ≥ 500` | `G₀` is chosen by the proof |
| §56.5 [sub:decay-5] | the sum over the stages assumes `C_pad ≥ 1` and at most `C_J log K` stages | `C_pad` may be increased, and the number of the stages is bounded in the same way |
| §45.4 [sub:packet-4] | the bounds of `log W` and `V` are required on the whole torus | only the values in `D` enter; outside, `log W` is extended as a Lipschitz function and `V` by zero |
| (68.2) [disp:lower:1] | `SquareBound` asks for the bound on all balls of scaled radius at most `25`, whose side can be `50 + λ`; the paper has at most `50` | the supplier `lower_square` gives it on these balls |
| (68.6) [disp:lower:5], (68.8) [disp:lower:7] | the side satisfies `λ l ≥ 3 e^{6c(u+1)}`, slightly more than printed; the constants come first, with `c_* < 1/10` | the sides in §§69, 70 are much larger |
| §69.3 [ss:limit:3] | the embedding of a torus vector into the plane is stated for vectors that vanish outside a ball of radius `ρ` with `4ρ + 2 ≤ l` | the vectors are cut off before they are moved |
| (69.4) [disp:limit:4] | the identification of the kernel on a torus also assumes `h ≤ h₀` and that the energies lie in the strip | the identity without these conditions is `lintegral_kernelNu` |

### 3.2 Narrower range

The public statement is not affected, because each theorem is applied only inside the narrower range.

| paper | Lean form | why it suffices |
|---|---|---|
| Lemma 28 [lem:screen], (51.1) [eq:P76] | the side is `P_* ⌈e^{C_N K}/P_*⌉` with `C_N ≥ 500`, for `7/2 ≤ E ≤ 4`; the paper has every multiple `N` of `P_*` with `log N = O(u)` | §§44–59 use this side; for other sides `Screen.layer_decay` and `screen_moment` are used directly |
| (59.5) [eq:C37] | `MarkedDecay` gives some even side with `e^{C_N K} ≤ N ≤ 2 e^{C_N K}` | the bound at one such side is what `last_step` starts from |
| §62 [point-bridge] | the density of a tile law to the Gaussian law is at most `3/2`, and all tiles have the same law; the paper allows `3` and different laws | all tile laws of §§60, 64 and 66 satisfy this |
| §47.2 [sub:incident-2] | the norm of the local Green function on the core is bounded for the standard Gaussian field, with an explicit constant; the paper has the base law of the tile | the density of the base law is bounded, and the factor is added where the bound is used |
| §50 [sec:propagation], damping | the damping has strength exactly one; the paper has a bounded strength | scaling gives every positive strength |
| §66 [growing], the range of the mesh | `2πu ≤ log(1/a) ≤ A u + 1`, without the extension to `2πu - O(1)` | the extension is not used |
| (65.1) [disp:last-scale:1] | `local_poisson`: the exterior is a real potential with a nonnegative diagonal absorption, and the square has radius one unit | §§65 and 66 have such an exterior; the factor of the tilt is added in `terminal_bound` |
| (61.1) [disp:screencheck:1] | the pure tile law and one precision; the mixed law and the coarse precision `t = k^{0.95}` are not stated | the mixed law enters §63 only through its pure part |
| (68.2) [disp:lower:1] | the first bound is on the reference mesh, on balls of the torus distance | `coarse_square` and `square_move` carry it to the fine mesh |
| (68.7) [disp:lower:6] | the translation is at most `e^{-2T}` in units of the standard deviation of the common variable | §68.4 [ss:lower:4] uses translations of this size |
| §69.3 [ss:limit:3], end | the identity of the lattice sums is stated for the periodic matrix, not for the twisted one | the twisted torus is not used |

### 3.3 Weaker constant or rate

The public statement is not affected, because the constants of the main theorems are not specified, and the exponents below leave room at every place of use.

| paper | Lean form | why it suffices |
|---|---|---|
| (54.2) [eq:C1] | `Removal.Incident` has one number of copies, free parameters, and no term `m_i` | as a hypothesis it is weaker than (54.2), and the proof of Proposition 29 [pr:decay] needs no more |
| (45.1) [eq:P41] | after smoothing and restriction the density is at most `e^{u^{17/20}}`; the record of the pins, `IsPinned`, is used with at most `u^{42}` pins, in the paper `O(u^{41})` | both stay below the loss `e^{ηP}` with `P = u^{0.9}` |
| §47.2 [sub:incident-2] | `Incident.column_fine` does not state the `H¹` bound of the leading column, nor that the coefficients vanish off `D₀` | (47.4) [eq:P54] uses the maximum, the `ℓ¹` bound and the second norm |
| (47.3) [eq:P53], as used in §§60.4, 66 | the record `Well.PinColumn` (`Well/PinLaw.lean`), in which this relation is passed on, asks only that the error is supported in the core, not on the neighbours of `D₀` as in the paper and in `Incident.column_fine` | the data (47.5) [eq:P55] are deduced from the second norm of the error and its support in the core |
| (47.5) [eq:P55], (47.6) [eq:P56] | `Incident.PinData` requires the first three data at every point | `Incident.pinData_of_relations` gives them at every point |
| §47.4 [sub:incident-4] | the defect is bounded by the first power `C/(1 + A \|G\|)`, in the paper by the second; the bound for the old shift has one more term; the relative factor of the small response is `κ^{-603}`, in the paper `κ^{-604}` | on the set `\|G\| > u^{604}/A` the first power is enough, and the last scale is chosen after the extra term; the conclusion has the factor `u^{-600}` of the paper |
| §§49.2, 51.3 [sub:readings-2, sub:screen-3] | coefficients at most `u²` instead of `O(u)`; loss `e^{C'u}` of the inverse | the product with the shifts is still at most `u^{-3}` |
| §50.2 [sub:propagation-2] | the number of long steps is at most `r^{0.66}` and that of short steps at most `r^{0.76}`, without two cases for the mesh | the total exponent is `0.78`, and `0.9` is available |
| (57.1) [eq:C27] | `mask_cap` is averaged over the statuses, the clocks and the shifts | §59 uses the averaged bound; no bound at fixed statuses is claimed |
| §54.5 [sub:clock-5] | the cost of the martingale has a factor `1 + 3C₅T` or `1 + 6C₅T` | the cost has a large negative power of `𝓑`, and `T` is at most a power of `𝓑` |
| (56.4) [eq:C19] | `𝓕 ≥ 𝓑^{-4}` instead of `𝓑^{-3}` | the errors in §56.3 have higher powers, and `𝓕 ≥ c Z ρ` is kept |
| §57 | the probes are moved out of the cores of the tiles only, not out of the rows next to them; their aperture is bounded by an average | the later statements ask only for sites off the core |
| §60.2 [ss:well:2], §60.4 [ss:well:4] | the commutator is at most `e^{-k^{0.03}}`; the leading column is at most `k^{C'}`; the exceptional probability of the second measurement is `e^{-D'k}` for every given `D'` | the residual needed is `e^{-k^{0.005}}`; the last scale is chosen after `C'`; §60.4 needs only a power of `e^{-k}` |
| §61.1 [ss:screencheck:1] | the fourth moment is taken in units of the pitch, with loss `e^{(8+η)P}`; unmarked tiles have strength zero | the change of units is a power that `e^{ηP}` absorbs |
| §64.4 [ss:recursion:4] | the fourth moment per unit is at most `e^{2k}`, in the paper `e^{o(k)}` | (44.3) [eq:A4] asks for this bound only |
| §65.3 [ss:last-scale:3] | the aperture of a probe is at most `N^{-1}`, for every mask and at all times | the paper has a smaller bound at the final state; the feedback argument needs `N^{-1}` |
| §§65.5, 66.3 [ss:last-scale:5, ss:growing:3] | `LastTest` and `GrowTest` give some period in a range, not the nearest even one, and the power `40` | §§10 and 67 ask for one period and the power `40` |
| §53.4 [sub:route-five-4] | the function `Y` that replaces the tile energy is at most `e^T`, in the paper `C e^{T/2}` | the deviation of the box average is still `e^{7T-u}`, and (53.5) [eq:G110] is the same |
| §69.2 [ss:limit:2], step 3 | the bound is for the integral of the pointwise curvature, without the singular part of the second derivative | the gap estimate uses almost every parameter |
| §71.1 [ss:support:1] | `strip_support` has the error `C e^{-D √R}` for every fixed `D`, in the paper `e^{-cR}` | (71.2) [disp:support:2] has the error `e^{-√s}` |
| §71.2 [ss:support:2] | increments of the high-frequency field are estimated by interpolation, with the power `49/64` of the distance instead of `7/8` | the norm needed is that of `C^{3/4}` |
| §70.2 [ss:conditional:2], §70.3 [ss:conditional:3] | the density near the ends of the window has a factor `s^d`, in the paper `C(1+\|u\|)`; the square of the mean deviation is bounded instead of the variance | the small power is absorbed in the choice of the constants; the next step uses the mean deviation |
| §69.6 [ss:limit:6] | `reference_torus` gives, for each `R` and `v`, one finite measure with the properties that (69.7) [disp:limit:7] uses, without saying that it is the kernel of a torus | this is enough for the limiting law; §70.4 uses `reference_pair`, which is a statement about the kernel of a torus |

### 3.4 Order of the constants

In §§54–56 the thresholds for the number of copies `n` and for the time grid are chosen after the scales `m`, `L`, `H`, `D` and after the allowed error `η`. So the `o_n(1)` of these internal statements is not asserted to be uniform in the scales; this is harmless, because each user fixes the scales first and there are finitely many steps. This concerns `initial_selected`, `moving_threshold`, `moving_energy`, `offset_select`, `active_aperture`, `entropy_link`, `clip_weak`, `spatial_rows`, `spatial_inputs` and `halving_step`. The remaining `o(𝓕)` in (56.6) [eq:C21] is estimated in `halving_step`. In (54.3) [eq:C3] the constants are chosen after the space in which the data take their values; only one space is used. The public statement is not affected: Proposition 29 [pr:decay] in the form `removal_decay` has one threshold for all laws.

### 3.5 One half, or one part, of a statement

The public statement is not affected, because the missing part is proved elsewhere or is not used.

| paper | Lean form | the other part |
|---|---|---|
| Proposition 27 [pr:initial], the tile law | the law is described by its properties (`Tile.IsTileLaw`), not by the construction of §§45, 46 | the packet, the pins and the map of (46.2) [eq:P36] are stated by `PinTile`, `IsPinned` and `IsRealization`, and `Well.near_pins_exist` and the proof of `tile_initial` construct them |
| (44.2) [eq:A3] | almost every exterior instead of every | (54.2) [eq:C1] is an expectation |
| (54.3) [eq:C3] | the integrated bound is for `𝓡`, not divided by the volume | the bound for `𝓗` follows from the same hypothesis and is proved where it is used |
| (49.3) [eq:P67] | the determinant of the outer factor; the three relations of the columns are assumptions | `Readings.columns_family` and `Screen.exists_readings` supply the columns; the bound for the inverse is with §51 |
| (53.3) [eq:G108] | the maximum distance on the torus instead of the graph distance | the two distances differ by a factor at most two, so the constant changes by a factor four |
| (56.4) [eq:C19], (56.5) [eq:C20] | the bounds in terms of `ρ` and `𝓕` | the intermediate bounds are inside the proof |
| (61.1) [disp:screencheck:1] | the profile over the layers | `unit_moment`, `unit_probes` and `bare_exp` deduce the three uses |
| §63 [localize], the mixed bound between two probes | not stated | not used: §63 uses the bound for the pure sample |
| (67.1) [eq:commonblock] | pairs of sites, not blocks | §72 [assembly] uses pairs of sites only |
| the lower bound (L) | stated on one side of the spectrum, at `E = 4 - d` | the other edge follows from the symmetry of the law of the potential |

### 3.6 Equivalent and stronger forms, by section

These differences concern internal lemmas or the way in which a statement is written. In all sections `o(P)` and `o(1)` are written as an arbitrary fixed `η > 0` or as an explicit bound, "sufficiently large" is a threshold in the order of the paper, and integrability and measurability are proved or listed.

- **§44.** Distances on the contact torus are measured in units of the pitch. Where an inverse does not exist, Lean gives the matrix a fixed value; for the laws of the paper this is an event of probability zero.
- **§45.** The estimates of the corrector, the profile and the controls are stated for abstract weights, squares and vectors, with their constants. The norms are bounded on balls of radius one instead of unit squares. The energy may be on either side of the edge, which §66 uses.
- **§46.** The statements hold for every law of the class of 4.1, with displacement `p² e^{ηP}` and error `e^{-D P}`. The union of charts is for any finite family. The flow and the transport of §46.4 [sub:exposure-4] are for abstract maps with explicit constants.
- **§47.** The linear algebra of the pins is stated for arbitrary matrices and explicit constants. One theorem serves the pins of §§47, 60 and 66.
- **§§48, 49.** All parameters are free: the exponent of the fractional moment, the size of the pins, the scales `h`, `ρ` and `b`, and the patch. There is one more ordinary pin in the central cell, at distance at least `ρ/16` from the centre; the number of pins has the same bound.
- **§50.** The layers, the source and the probed functional are arbitrary, and the damping parameter may be any number between zero and the size of the pins. A damping of strength one gives every strength by scaling.
- **§51.** The step over one layer has a cutoff of the current at `e^{Cu}` and an additive error `e^{-Du}`. The comparison of the auxiliary law with the Gaussian law has a factor two in both directions. The conclusion holds for every pinned tile.
- **§§52, 53.** The marks may depend on the field in any measurable way with bounded values. The good event is imposed at the nodes of a time grid. The auxiliary square has scaled side between `e^{5T}` and `2e^{5T}`.
- **§§54–56.** The experiment is abstract: any law, any real symmetric matrix, any number of sites per unit. The base `𝓑`, the width `D`, the first index and the power of the error are free. Time integrals are sums over a grid with a mesh as small as one wants.
- **§§57–59.** The number `B₀ ≥ 1` is a parameter; the paper has `B₀ = 100`. The two annular passes of (57.2) [eq:C30] and (57.3) [eq:C31] are written as a record of premises. The probes are moved out of the cores after the return to the Gaussian torus.
- **§60.** The constants precede the number of tests, and `|u|` may be as large as `k^{0.4}`. The well is the event of the two bounds that are used later. The form bound holds with an absolute constant for every side.
- **§61.** The size of the marks and the precision of the charts are free, so that §§51, 61 and 66 use the same statements.
- **§62.** The two meshes are arbitrary in a logarithmic range. The radial cutoff has values in `[0,1]` and replaces a power by a disk of radius `r`.
- **§63.** The lengths are integers, and all errors are written. The pure row is cut at the distance `⌈ρ⌉`.
- **§64.** The premises are written for every law of the class, and the marked tile law contains the second possibility from the beginning.
- **§65.** Every mesh with `log(1/a) ≤ Ak` and every `|u| ≤ Ak` is allowed. The two meshes are compared through a moment of order `1/16` with error `N^{-200}`.
- **§66.** The number of sites per unit is `⌈1/a⌉`, so the inverse variance need not be a square. The energy at time zero is `(3 C_in + 1) u`, with every constant written.
- **§67.** The threshold is on `λ²(u - c_λ)`, and the period is given by a formula. The statements hold for every torus of sufficient side and for the plane, with constants that do not depend on the strip.
- **§68.** The parameter `o(T)` is one tolerance. The common square is a ball with an odd number of sites. The marks of §68.4 are defined by the common variable of the square.
- **§69.** The estimates hold at both edges, for even and odd sides, for every order of the derivative in the energy and for every Borel weight. The distance of finite measures is the one of bounded Lipschitz functions, on a complete metric space; laws are normalized by their mass at the end. The central set `X` is a ball of sites with area at least one, and local weights are divided by its area.
- **§70.** The intensity is used on Borel subsets of `[u-2, u+2]`. The exponents are written: `P = 34`, `α = d/6`, `D₀ = 4H + 12`. The patches overlap, with radius about ten units.
- **§71.** The event (71.3) [disp:support:3] is formulated for the field shifted by a constant. The constants in (71.2) [disp:support:2] do not depend on the number of doublings.

## 4. Other routes

At the following places the Lean proof does not follow the proof of the paper. The conclusions are those of the table.

### 4.1 The comparison law (§§44.2, 47.1, 59.2, 60.4, 64, 65.3, 66.1)

The paper compares the law of the total shift after `n` pieces with its limit as `n → ∞`. The library does not take the limit. It defines a class of laws, `IsCentralShift` (`Removal/CentralShift.lean`), by the bounds that the proofs use, shows in `partialShift_isCentralShift` that the total shift of finitely many pieces, conditioned to stay in the allowed interval, belongs to it, and states the initial bounds for every law of the class. The estimate of the early removal, `early_removal`, therefore holds for finite `n` with explicit errors.

### 4.2 The current with marks (§52)

The paper derives a differential inequality for the energy with a moving weight, (52.1) [eq:G14], through (52.4) [eq:G17] to (52.11) [eq:G24]. The library uses the moments of order `k` of the mixed channel, as in (40.10)–(40.16) of the paper on the bulk [hexagon:2612.01988](https://hexagonmath.org/2612.01988v2): the bounds of the drift at one state are `Current.edge_drift` (`Current/EdgeDrift.lean`), the joint moment inequality is `Current.edge_joint` (`Current/EdgeJoint.lean`), the energy is estimated in `Current.edge_energy` (`Current/EdgeEnergy.lean`), and the conclusion of §52.5 is `Current.edge_stopped` (`Current/EdgeStopped.lean`). The Brownian path is replaced by a Gaussian walk on a finite time grid, and stopping times by a test at every node. The displays (52.1) and (52.4)–(52.11) have no Lean statement. The bounds (52.2) [eq:G15] and (52.3) [eq:G16] occur in the form that `Current.edge_drift` needs, and the tests ask for a larger number of moments than the paper.

### 4.3 The bounds at time zero (§53)

- §53.2 [sub:route-five-2]: the regularized solution at `z = -i` is found by a contraction and not by Brouwer's theorem. The mean value inequality is applied to a deterministic statement: a test that holds for real `z` off a set of small harmonic measure holds at `-i` with a factor `1 + θ` (`Incoming.absorbing_tests`, `Incoming/AbsorbTests.lean`).
- §§53.3, 53.4: a block of tiles is repeated periodically, instead of a coupling of windows with an independent filling (`Incoming.tile_gap`, `Incoming/TileGap.lean`).
- (53.4) [eq:G109]: the paper estimates cosine modes on a rectangle. The library projects to constants on small squares and bounds the sum of all modes, `Incoming.tile_mass` (`Incoming/TileMass.lean`), by `C u³` per site.

### 4.4 Exposure of the marks (§46)

The set of good pairs in (46.3) [eq:P37] is a Borel set that differs by a null set from the pairs with a holomorphic extension; the paper gives it by balls and polynomial tests. For this reason the space of labels is a standard Borel space. The analyticity of `θ(t)²` in §46.4 is obtained from the power series of `4 arctan(√q)²` with `q = (1 - e^{-t})/(1 + e^{-t})`, not from the inversion of the cosine series.

### 4.5 The incident average (§47)

- §47.2: the bound of the maximum by the `H¹` norm, and the estimate with a pinned value, use averages over dyadic squares instead of reflected Fourier sums.
- §47: the inverse of the exterior block exists because a block of a strip is invertible almost surely; the paper adds a positive regularization.
- §47.3 [sub:incident-3]: the small column is estimated with real uniform variables instead of unit phases.

### 4.6 Pins, readings, propagation and the screen (§§48–51)

- (50.3) [eq:P72]: the lower bound for a product comes from the inverse moment of order `1/2`, `Pins.inverse_moment` (`Pins/Scalar.lean`). The paper uses the mean of the logarithm, the second bound of (48.2) [eq:P60], and Jensen's inequality.
- (49.1) [eq:P65]: the third bound uses the Green function of the whole torus and its logarithmic bound at the origin.
- §49.2 [sub:readings-2]: the sampling inequality uses averages on a coarse grid. In the expansion of the kernel the second frequency is integrated exactly and the remaining integral in one variable is compared with the continuous one.
- §49.3 [sub:readings-3]: the exponential weight is a minimum of distance functions, not a product of disjoint cutoffs. The form is real and symmetric, so the terms of first order cancel.
- §51.2 [sub:screen-2]: the bounds of the ideal inverse are obtained by averaging one Gaussian coordinate at a time, not from the Dirichlet inverse of a chart. When the cells are large compared with the mesh, the auxiliary pins are made by translations of one site per cell; the paper does not separate this case.

### 4.7 The confined well and its screen (§§60, 61)

- §§60.2, 60.3 [ss:well:2, ss:well:3]: two minima of the quadratic form are compared (`Well.well_law`, `Well/Law.lean`), instead of using that the lowest eigenvalue is simple and differentiable. Positivity of the ground state is not used.
- §61.2 [ss:screencheck:2]: as in 4.6, the ideal inverse is estimated coordinate by coordinate.

### 4.8 Two meshes, localization and the last scales (§§62–66)

- §63: one product law of the mixed sample, the independent fillings and the pure sample (`coupleLaw`, `Shift/TileCouple.lean`) replaces conditional kernels. The variance in §63.4 [ss:localize:4] is bounded by a covariance estimate for a family with few dependent pairs (`dep_sum_le`, `Shift/LocalVar.lean`).
- §62: the projection to the common variables is written as an integral over the fluctuations, which is defined everywhere.
- (64.4) [disp:recursion:4]: the induction uses the majorant `B(2 - 1/k)`.
- §66.3 [ss:growing:3]: the box excess comes from a localization at the radius `e^{300P}` with the error `ρ³ e^{-u}`; the conclusion has the power `u^{-500}` of the paper.

### 4.9 Lower bounds across two meshes (§68)

The vector in (68.3) [disp:lower:2] is not chosen as a measurable function of the field; only the event that it exists is used. The bound on the plane does not use pure point spectrum. The marks in §68.4 [ss:lower:4] are defined by the set of translations at which the good event fails.

### 4.10 The scaling limit (§69)

- §69.2 [ss:limit:2]: the curvature of the sums of eigenvalues is estimated by second differences, which include crossings.
- §69.4 [ss:limit:4]: the comparison of two tori sums over states in one direction and then exchanges the tori. All tori read the same sample on the plane. The comparison with the plane uses the lower semicontinuity of whole eigenfunctions, with the mass at the origin as weight, and not the Borel–Cantelli lemma.
- §69.5 [ss:limit:5]: two one-sided inequalities replace a bijection of the eigenvalues. The measure `limitLaw` is defined from one sequence of meshes and sides and then shown not to depend on it.
- §69.6 [ss:limit:6]: laws of radii are compared through closed sets, `measure_le_thickening` (`Volume/Distance.lean`), without a coupling.
- (69.8) [disp:limit:8], second line: for fixed `s` the mesh tends to zero first, and the window is closed afterwards; the paper takes a diagonal sequence.

### 4.11 The conditional law (§70)

- §70.2 [ss:conditional:2]: the translated squares are described by a relative depth, and two pairs of states are compatible because each state has more than half of its mass in one of two connected balls and the energies are separated. The paper puts the vectors in one Hilbert space and uses orthogonality.
- §70.4 [ss:conditional:4]: two comparisons of finite measures, `mix_invert` (`Cond/Reference.lean`), replace a coupling. One reference torus is chosen for each `R`, before the energy.

### 4.12 The support (§71)

- §71.1 [ss:support:1] and the end of §71.4: only tori are compared. The second torus is reached by doubling the period, `fixed_double` (`Support/Fixed.lean`), and the limiting law by `limitLaw_rate` (`Scaling/Law.lean`). The comparison with the plane that is printed in (71.2) [disp:support:2] is not needed.
- §71.3 [ss:support:3]: the ground state of the square is isolated by an explicit gap of the discrete square, `box_gap` (`Support/Box.lean`), instead of compactness in `H¹`.
- §71.4 [ss:support:4]: the average is over one translation, uniform in an interval.

### 4.13 Displays without a Lean statement

| paper | what the library has instead |
|---|---|
| (52.1) [eq:G14], (52.4) [eq:G17], (52.5) [eq:G18], (52.6) [eq:G19], (52.7) [eq:G20], (52.8) [eq:G21], (52.9) [eq:G22], (52.10) [eq:G23], (52.11) [eq:G24] | the moment method of 4.2 |
| (48.2) [eq:P60], the bound for the logarithm | the inverse moment, 4.6 |
| (56.2) [eq:C17] | the first step in the proof of `halving_step` |
| (58.2) [eq:C42], (58.3) [eq:C43] | steps in the proofs of `strip_norm` and `strip_Good` |
| (59.1) [eq:C33], (59.2) [eq:C34], (59.3) [eq:C35], (59.4) [eq:C36] | steps in the proof of `feedback` |
| (59.6) [eq:C38] | a step in the proof of `green_of_probe` |
| (65.2) [disp:last-scale:2] | a step in the proof of `local_poisson` |
| the twisted torus at the end of §69.3 [ss:limit:3] | not used |
