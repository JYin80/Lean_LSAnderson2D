# The paper and the Lean library

The document has three parts: Part I, the main statements, §§1–3 and §§35–48; Part II, §§4–16; Part III, §§17–34. Section numbers such as "Section 3.4" refer to Part I. Line numbers "TeX n" refer to the LaTeX source of the draft of 14 December 2026, before the corrections of Section 3.7.

# Part I. Main statements, spectral sections and transmission

This part compares

> Fan Yang and Jun Yin, *The localization scale of the planar Gaussian Anderson model throughout the bulk* (draft of 14 December 2026; hexagon:2612.01988, version 2)

with its Lean 4 / Mathlib formalization in this repository, for §§1–3 and §§35–48. The paper is version 2 of [hexagon:2612.01988](https://hexagonmath.org/2612.01988v2), which is not included in this repository. The Lean code follows its text with 26 corrections, listed in Section 3.7; the numbers of all results and equations are unchanged. Results and equations are cited by their number in that PDF and their TeX label, for example Theorem 1 [thm:bulk]. Lean declarations are cited by name and file. Files in tables are relative to the folder `Anderson2D/`. All declarations live in the namespace `Anderson2D` or one of its sub-namespaces; each short name used here, with its file, determines the declaration.

Words used for the relation between a formula and its Lean form:

- *same*: the same statement, up to notation and to the general conventions of Sections 1.4 and 3.5;
- *equivalent*: a different but equivalent formulation;
- *stronger*, *weaker*: the Lean statement implies, or is implied by, the statement of the paper; a weaker form is always followed by the reason why it suffices;
- *definition*: the formula introduces a notation, and the Lean object is a definition.

## 1. What is proved

### 1.1 Main statements

| paper | proposition | theorem | file |
|---|---|---|---|
| Theorem 1 [thm:bulk], all clauses | `BulkTheorem` | `bulkTheorem_holds` | `Statement/Main.lean` |
| §2 [sec:intro], fixed intervals crossing zero | `FixedIntervalTarget` | `fixedInterval_holds` | `Statement/Main.lean` |
| §2 [sec:intro], the regular scale, (2.8) [eq:joint] | `RegularScaleTarget` | `regularScale_holds` | `Statement/Main.lean` |

The three propositions are closed: they have no parameters and no hypotheses beyond the ranges of the constants that the paper fixes. They are definitions in `Anderson2D/MainDefs.lean`, which imports only Mathlib and contains every definition that their meaning depends on. The three theorems have no premises:

```lean
theorem bulkTheorem_holds : BulkTheorem
theorem fixedInterval_holds : FixedIntervalTarget
theorem regularScale_holds : RegularScaleTarget
```

No external result is assumed. What the paper cites from the literature is proved in the library or taken from Mathlib, and no theorem of the library has a cited result as a hypothesis.

The proof of Theorem 1 [thm:bulk] has the shape of the paper. The sharp input, Proposition 19 [prop:sharp], enters §§36–48 through two statements: `SharpEntryHyp` (`Anderson2D/Native/Defs.lean`) for the transmission argument, proved as `sharp_entry` (`Anderson2D/Statement/Main.lean`), and `SharpSpectralHyp` (`Anderson2D/Sharp/SpectralEntry.lean`) for the density of states, proved as `sharp_spectral` (`Anderson2D/Statement/Main.lean`). The theorem that contains all of §3 [sec:spectral] and §§36–48 is

```lean
theorem bulkTheorem_of_sharp (hT : ∀ κ : ℝ, 0 < κ → κ < 4 → SharpEntryHyp κ)
    (hS : ∀ κ a : ℝ, 0 < κ → κ < 4 → 0 < a → SharpSpectralHyp κ a) : BulkTheorem
```

in `bulkTheorem_of_sharp` (`Anderson2D/Statement/Final.lean`). The two corollaries follow from Theorem 1 [thm:bulk] alone, by `fixedInterval_of_bulk` (`Anderson2D/Statement/Corollaries.lean`) and `regularScale_of_bulk` (`Anderson2D/Statement/Corollaries.lean`).

### 1.2 Theorem 1 in Lean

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

The clauses, in the order of the statement:

| clause of Theorem 1 [thm:bulk] | Lean | relation |
|---|---|---|
| "for all sufficiently large M", constants after κ, a, B | `∃ cLow cHigh c C C₀ M₀, … ∀ M, M₀ ≤ M → …` | same order; one set of constants for all clauses. `cLow`, `cHigh` are c_−, C_+ |
| state counts (2.5) [bulk:counts] on tori, uniform in E ∈ I_κ and l ≥ e^{BK_E} | `countBound` | same three bounds, with the explicit constants c and C for ≍ |
| the bounds for E[n_s/(n∨1)] and E[n_>/(n∨1)] | second part of `tailBound` | same |
| (2.6) [bulk:fractional], every deterministic v ∈ I_κ, every torus | `greenBound` | stronger: H_l − v is almost surely invertible and the moment is integrable |
| (2.7) [bulk:variation] on every torus, every Borel J ⊆ I_κ | `variationBound` | same, both inequalities; the supremum over t is inside the expectation |
| (2.7) [bulk:variation] on the plane | `planeVariationBound` in `planeClauses` | same |
| almost surely pure point, simple, exponentially decaying | `PurePointOn`, `SimpleOn`, `DecayOn` in `planeClauses` | same |
| state counts (2.5) [bulk:counts] on the plane | `planeCountBound` in `planeClauses` | equivalent |

No clause is weaker than in the paper. The definitions used in the clauses are short; the four that carry the torus statement and the one that carries the plane are

```lean
def tailBound (n bad : (Site l → ℝ) → ℝ) (q : ℝ) : Prop :=
  Integrable bad (noiseLaw l) ∧
  Integrable (fun ω => bad ω / max (n ω) 1) (noiseLaw l) ∧
  (∫ ω, bad ω ∂noiseLaw l) / (∫ ω, n ω ∂noiseLaw l) ≤ q ∧
  (∫ ω, bad ω / max (n ω) 1 ∂noiseLaw l) ≤ q

def countBound (l : ℕ) [NeZero l] (M a E cLow cHigh c C : ℝ) : Prop :=
  ∃ N : (Site l → ℝ) → Counts,
    realizesCounts M a E cLow cHigh N ∧
    Integrable (fun ω => (N ω).total) (noiseLaw l) ∧
    (let density := (∫ ω, (N ω).total ∂noiseLaw l) / (l : ℝ) ^ 2
     c * height M E ^ 2 / M ≤ density ∧ density ≤ C * height M E ^ 2 / M) ∧
    tailBound (fun ω => (N ω).total) (fun ω => (N ω).small)
      (C * Real.exp (-c * scale M E)) ∧
    tailBound (fun ω => (N ω).total) (fun ω => (N ω).large)
      (C * Real.exp (-Real.exp (c * scale M E)))

def greenBound (M v c C C₀ : ℝ) (x y : Site l) : Prop :=
  (∀ᵐ ω ∂noiseLaw l, IsUnit (pencil M v ω).det) ∧
  Integrable (greenHalf M v x y) (noiseLaw l) ∧
  (∫ ω, greenHalf M v x y ω ∂noiseLaw l) ≤
    C * Real.sqrt (Real.sqrt M) *
      Real.exp (-c * (torusDist x y : ℝ) / Real.exp (C₀ * scale M v))

def variationBound (M c C C₀ : ℝ) (J : Set ℝ) (x y : Site l) : Prop :=
  ∃ D V : (Site l → ℝ) → ℝ, Integrable D (noiseLaw l) ∧ Integrable V (noiseLaw l) ∧
    (∀ᵐ ω ∂noiseLaw l,
      (∃ v U, simpleFrame M ω v U) ∧
      ∀ v U, simpleFrame M ω v U →
        BddAbove (frameOrbit J v U x y) ∧
        D ω = sSup (frameOrbit J v U x y) ∧ V ω = frameVariation J v U x y) ∧
    (∫ ω, D ω ∂noiseLaw l) ≤ (∫ ω, V ω ∂noiseLaw l) ∧
    (∫ ω, V ω ∂noiseLaw l) ≤ C * Real.sqrt M *
      ∫ v in J, Real.exp (-c * (torusDist x y : ℝ) / Real.exp (C₀ * scale M v))

def planeClauses (κ a cLow cHigh c C C₀ M : ℝ) : Prop :=
  ∃ μ : (Plane → ℝ) → Plane → Plane → ComplexMeasure ℝ,
    (∀ᵐ ω ∂planeLaw, IsSpectralKernel M ω (μ ω)) ∧
    (∀ x y : Plane, ∀ J : Set ℝ, MeasurableSet J → J ⊆ bulk κ →
      planeVariationBound M c C C₀ μ J x y) ∧
    (∀ᵐ ω ∂planeLaw,
      PurePointOn (bulk κ) (μ ω) ∧ SimpleOn M ω (bulk κ) ∧ DecayOn M ω (bulk κ)) ∧
    ∀ E ∈ bulk κ, planeCountBound M a E cLow cHigh c C
```

### 1.3 The two corollaries in Lean

```lean
def FixedIntervalTarget : Prop :=
  ∀ κ B : ℝ, 0 < κ → κ < 4 → 0 < B →
    ∃ cLow cHigh c : ℝ, 0 < cLow ∧ cLow < cHigh ∧ 0 < c ∧
      ∀ α β : ℝ, -4 + κ ≤ α → α < β → β ≤ 4 - κ →
        ∃ cJ CJ MJ : ℝ, 0 < cJ ∧ 0 < CJ ∧ 1 < MJ ∧ ∀ M : ℝ, MJ ≤ M →
          (planeSetBound M (Set.Icc α β)
              (fun e ψ => planeHalfMassWithin ψ (Real.exp (cLow * scale M e)))
              cJ (CJ * Real.exp (-c * scale M 0)) ∧
            planeSetBound M (Set.Icc α β)
              (fun e ψ => ¬planeHalfMassWithin ψ (Real.exp (cHigh * scale M e)))
              cJ (CJ * Real.exp (-Real.exp (c * scale M 0)))) ∧
          ∀ (l : ℕ) [NeZero l], Real.exp (B * M) ≤ (l : ℝ) →
            torusSetBound l M (Set.Icc α β)
                (fun e ψ => halfMassWithin ψ (Real.exp (cLow * scale M e)))
                cJ (CJ * Real.exp (-c * scale M 0)) ∧
              torusSetBound l M (Set.Icc α β)
                (fun e ψ => ¬halfMassWithin ψ (Real.exp (cHigh * scale M e)))
                cJ (CJ * Real.exp (-Real.exp (c * scale M 0)))

def RegularScaleTarget : Prop :=
  ∀ α β : ℝ, α < β → ((0 < α ∧ β < 4) ∨ (-4 < α ∧ β < 0)) →
    (∃ aI bI CI cI MI : ℝ, 0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 1 < MI ∧
      ∀ M : ℝ, MI ≤ M →
        planeSetBound M (Set.Icc α β)
          (fun _ ψ => planeHalfMassWithin ψ (Real.exp (bI * M)) ∨
            ¬planeHalfMassWithin ψ (Real.exp (CI * M)))
          cI (CI * Real.exp (-aI * M))) ∧
    ∀ B : ℝ, 0 < B →
      ∃ aI bI CI cI MI : ℝ, 0 < aI ∧ 0 < bI ∧ 0 < CI ∧ 0 < cI ∧ 1 < MI ∧
        ∀ M : ℝ, MI ≤ M → ∀ (l : ℕ) [NeZero l], Real.exp (B * M) ≤ (l : ℝ) →
          torusSetBound l M (Set.Icc α β)
            (fun _ ψ => halfMassWithin ψ (Real.exp (bI * M)) ∨
              ¬halfMassWithin ψ (Real.exp (CI * M)))
            cI (CI * Real.exp (-aI * M))
```

In `FixedIntervalTarget` the thresholds and the rate c depend on κ and B only, and the constants with the index J on the interval as well. This is the reading of the paper, where c_−, C_+ and c are those of Theorem 1 [thm:bulk]. In `RegularScaleTarget` the plane constants do not depend on B. The exceptional set of (2.8) [eq:joint], the complement of (e^{b_I M}, e^{C_I M}], is written as "radius ≤ e^{b_I M} or radius > e^{C_I M}".

### 1.4 Conventions

- **Sites.** The torus of side l is `ZMod l × ZMod l`, for every l ≥ 1; the plane is `ℤ × ℤ`. Matrix entries are written with the row first, so `greenHalf M v x y` is the entry (y, x), as in (2.6) [bulk:fractional].
- **Shifts.** The hopping is the sum over the four directed steps, counted with multiplicity. For l ≥ 3 this is the adjacency matrix of the torus. For l = 2 the two steps of one direction coincide and the entry is 2; for l = 1 all four return to the site and the entry is 4. This is what the sum over \|z\|₁ = 1 in (2.1) [eq:model] says on these tori, and the estimates "on every torus" include them.
- **Disorder.** The parameter is the real number M = λ^{−2}. The condition λ < 1 is the condition M > 1.
- **Law of the potential.** The sample is the family ω = (v_x) of independent standard Gaussians, and the potential at x is ω_x/√M. `noiseLaw_map_potential` (`Anderson2D/Model/Finite.lean`) states that the potential at one site has the law N(0, 1/M). The sites are independent because `noiseLaw` is defined as a product measure.
- **Radius.** `halfMassWithin ψ r` says that some closed ball of radius r carries at least half of the mass. The number rad(ψ) of (2.2) [eq:radius] is `halfMassRadius` (`Anderson2D/Count/Radius.lean`) for the torus, and for unit vectors the two are related by `halfMassWithin_iff_radius_le` (`Anderson2D/Count/Radius.lean`).
- **Eigenvectors.** Torus counts are read from any orthonormal eigenbasis with distinct eigenvalues. The statement contains the assertion that one exists almost surely, and its counts are equal to those of every such basis.
- **Junk values.** Lean functions are total. The inverse of a singular matrix is 0, the integral of a function that is not integrable is 0, x/0 = 0, and the supremum of an unbounded set of reals is 0. None of these can make a clause true by accident: invertibility, integrability and boundedness of the set over t are asserted wherever they matter. On the plane, expectations of nonnegative quantities are upper integrals with values in [0, ∞], and the total density is asserted to be finite.
- **Probability.** "Almost surely" is `∀ᵐ` with respect to `noiseLaw l` or `planeLaw`.

### 1.5 Definitions behind the statements

All are in `Anderson2D/MainDefs.lean`, except where a file is named.

**Parameters and torus**

| paper | Lean | relation |
|---|---|---|
| M = λ^{−2}, 0 < λ < 1, (2.1) [eq:model] | — | the real parameter `M`; every statement is for M ≥ M₀ with M₀ > 1 |
| I_κ = [−4+κ, 4−κ] | `bulk` | same |
| h(v), K_v, (2.3) [bulk:scale] | `height`, `scale` | same formulas |
| I_E = E + [−a, a]/K_E, (2.3) [bulk:scale] | `energyWindow` | same, closed interval |
| the torus 𝕋_l | `Site` | pairs in ZMod l × ZMod l, every l ≥ 1 |
| the max distance d on 𝕋_l | `cyclicDist`, `torusDist` | same, a natural number |
| the hopping A, (2.1) [eq:model] | `hopping` | the four directed steps, counted with multiplicity (Section 1.4) |
| the law of the potential, (2.1) [eq:model] | `noiseLaw`, `planeLaw` | independent standard Gaussians v_x; the potential is v_x/√M |
| H_l, H_l − v | `hamiltonian`, `pencil` | same, as complex matrices |
| \|(H_l − v)^{−1}_{yx}\|^{1/2} | `greenHalf` | same, with Mathlib's matrix inverse |
| rad(ψ) ≤ r, (2.2) [eq:radius] | `halfMassWithin`, `planeHalfMassWithin` | "some ball of radius r carries at least half of the mass", r real; on tori equivalent by `halfMassWithin_iff_radius_le` (`Anderson2D/Count/Radius.lean`); on the plane only the test is used |

**Torus statistics**

| paper | Lean | relation |
|---|---|---|
| eigenpairs of H_l | `simpleFrame` | orthonormal eigenvectors with distinct eigenvalues; one exists almost surely (`ae_exists_simpleFrame`, `Anderson2D/Spectral/Simple.lean`) |
| n, n_s, n_>, (2.4) [bulk:tests] | `Counts`, `frameCounts`, `realizesCounts` | same; the count does not depend on the frame |
| (2.5) [bulk:counts] and the expected fractions | `tailBound`, `countBound` | stronger: measurability and integrability are part of the statement |
| (2.6) [bulk:fractional] | `greenBound` | stronger: adds almost sure invertibility of H_l − v and integrability |
| (2.7) [bulk:variation] on tori | `atomEntry`, `frameVariation`, `frameOrbit`, `variationBound` | same, with \|μ_yx\|(J) and the supremum over t written by the eigenvectors |
| counts over a fixed energy set | `frameTally`, `realizesTally`, `torusSetBound` | same, for any test of the pair (eigenvalue, eigenvector) |

**Plane**

| paper | Lean | relation |
|---|---|---|
| ℤ², the max distance | `Plane`, `planeDist` | same |
| H_∞ | `planeApply` | the formula (2.1) [eq:model] on functions; no self-adjoint extension is chosen |
| eigenvalue and eigenvector | `IsPlaneEigen`, `IsUnitVec` | nonzero square-summable solution of Hψ = eψ; norm one |
| μ_yx(J) = ⟨δ_y, 1_J(H)δ_x⟩ | `IsResolventColumn`, `IsSpectralKernel` | a family of complex measures whose Stieltjes transforms are the resolvent columns; it exists (`isSpectralKernel_spectralKernel`, `Anderson2D/Plane/Construct.lean`) and is unique (`isSpectralKernel_unique`, `Anderson2D/Plane/Kernel.lean`) |
| (2.7) [bulk:variation] on the plane | `evolutionEntry`, `planeVariationBound` | same, as upper integrals with values in [0, ∞] |
| pure point, simple, exponentially decaying | `PurePointOn`, `SimpleOn`, `DecayOn` | same; the atoms are eigenvalues by `isPlaneEigen_of_atom` (`Anderson2D/Plane/Atom.lean`) |
| states anchored at the origin | `AnchoredAtOrigin`, `anchoredCount` | the lexicographically first maximum of the modulus is at the origin, as in the paper |
| (2.5) [bulk:counts] on the plane | `planeCountBound` | equivalent: products instead of quotients, since 0 < 𝒩 < ∞ is part of the statement |
| all plane clauses at one M | `planeClauses` | the conjunction, with one spectral kernel |
| counts over a fixed energy set | `planeSetBound` | same |

**Targets**

| paper | Lean | relation |
|---|---|---|
| the clauses separately | `FractionalTarget`, `TorusCountTarget`, `TorusVariationTarget`, `PlaneTarget` | the four parts of `BulkTheorem`; the theorem and the parts imply each other by `bulkTheorem_of_targets` (`Anderson2D/Statement/Bulk.lean`) and `targets_of_bulkTheorem` (`Anderson2D/Statement/Combination.lean`) |

The statements are not empty. The file `Anderson2D/Statement/Final.lean` contains checked examples that instantiate every clause at a concrete point: κ = a = B = 1, E = 0, the torus of side 7, two distinct sites, J = [−1, 1]. `Anderson2D/Statement/Corollaries.lean` does the same for the two corollaries.

## 2. Tables

### 2.1 Numbered results

| result | TeX label | Lean | file | relation |
|---|---|---|---|---|
| Theorem 1 | [thm:bulk] | `BulkTheorem`, `bulkTheorem_holds`, `bulkTheorem_of_sharp` | `MainDefs.lean`, `Statement/Main.lean`, `Statement/Final.lean` | same or stronger, clause by clause (Section 1.2) |
| Theorem 21 | [thm:preparation] | — | — | no Lean statement; not used in the proof of Theorem 1 (Section 4.1) |
| Proposition 22 | [prop:good] | — | — | no Lean statement; not used in the proof of Theorem 1 (Section 4.1) |
| Proposition 23 | [intro:thm] | `fractional_of_sharp`, `fractionalTarget_of_sharp`, `fractional_of_native` | `Statement/Fractional.lean`, `Comparison/Fractional.lean` | stronger (Section 3.2) |
| Lemma 24 | [ph:law] | `density_bounds`, `completion_recovers`, `aux_sampling`, `torus_incident`, `incident_power`, `exposed_average`, `fourth_moment`, `law_mass_le_one`, `stdCellLaw_isProb` | `Sampling/Density.lean`, `Sampling/AuxSampling.lean`, `Comparison/AngularTorus.lean`, `Variation/Incident.lean`, `Sampling/SpecAvg.lean`, `Sampling/Fourth.lean`, `Profiles/GridBridge.lean`, `Comparison/PassGrowth.lean` | split into parts, none weaker (Section 3.2) |
| Lemma 25 | [ph:resonance] | `resonance`, `cellChoice_exists`, `cellData_of_resonance` | `Transmission/Resonant/Resonance.lean`, `Comparison/SplitCell.lean`, `Boundary/ShellMatrix.lean` | stronger: one choice of constants for all energies of the bulk (Section 3.2) |
| Proposition 26 | [ct:budget] | `ctBudget_of_native`, `ctBudget_of_native'`, `ctNativeOut_of_sharp` | `Native/Budget.lean`, `Native/NativeOut.lean` | equivalent, split into parts (Section 3.2) |
| Proposition 27 | [ph:small] | `SmallEnergyTarget`, `small_energy`, `SmallEnergySplit`, `small_energy_split` | `Variation/Experiment.lean`, `Profiles/SmallEnergy.lean`, `Comparison/SplitCell.lean` | equivalent; a second form for the exact splitting of the strengths used in §46 (Section 3.2) |
| Lemma 28 | [ph:annulus] | `annulus_contract` | `Comparison/Annulus.lean` | same, with the explicit error N^{−101} (Section 3.2) |
| Fixed intervals, §2 | — | `FixedIntervalTarget`, `fixedInterval_holds`, `fixedInterval_of_bulk` | `MainDefs.lean`, `Statement/Main.lean`, `Statement/Corollaries.lean` | same (Section 1.3) |
| The regular scale, §2 | — | `RegularScaleTarget`, `regularScale_holds`, `regularScale_of_bulk` | `MainDefs.lean`, `Statement/Main.lean`, `Statement/Corollaries.lean` | same on the plane; on tori all three estimates need l ≥ e^{BM} (Section 3.1) |

Proposition 19 [prop:sharp] belongs to §§4–34. In the range of this part it is only used, through `SharpEntryHyp` and `SharpSpectralHyp`; what these two statements keep of it is described in Section 3.2.

### 2.2 Displayed formulas

A dash means that no Lean statement corresponds to the formula alone. Where such a formula is a step of a proof, the relation column names the theorem whose proof contains it.

"Same" is meant up to the general changes of form of Section 3.5. Two kinds of premises are not repeated in every row: the conditions of Section 3.3 (`ShellPathHyp`, `CellAdmissible`, `IncidentHyp`, `SpatialHyp`), and Proposition 19 [prop:sharp] in the forms `SharpEntryHyp` and `SharpSpectralHyp` of Section 3.2. Where the paper displays a chain of relations and the library states only its last bound, the row says "the final bound".

**§2 [sec:intro] and §3 [sec:spectral]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (2.1) | [eq:model] | `hamiltonian`, `planeApply`, `noiseLaw_map_potential` | `MainDefs.lean`, `Model/Finite.lean` | same; the theorem gives the law N(0, 1/M) of the potential at one site, for every M > 0. The sites are independent because `noiseLaw` is a product measure |
| (2.2) | [eq:radius] | `halfMassRadius`, `halfMassWithin_iff_radius_le` | `Count/Radius.lean` | equivalent, for unit vectors on a torus: "radius ≤ r" is the closed half-mass test at the real cutoff r. On the plane only the test `planeHalfMassWithin` is used |
| (2.3) | [bulk:scale] | `height`, `scale`, `energyWindow`, `continuous_scale` | `MainDefs.lean`, `Plane/HalfMassTest.lean` | same; continuity of E ↦ K_E is a separate theorem |
| (2.4) | [bulk:tests] | `frameCounts`, `anchoredCount` | `MainDefs.lean` | same: each state is tested at its own eigenvalue |
| (2.5) | [bulk:counts] | `torusCountTarget_of_row`, `planeTarget_of_torus` | `Count/TorusCount.lean`, `Statement/Plane.lean` | split into parts: tori, from (2.7), (48.2) and (48.5); plane, from the torus statements. Together the count clauses of `BulkTheorem` |
| (2.6) | [bulk:fractional] | `fractionalTarget_of_sharp` | `Statement/Fractional.lean` | stronger: almost sure invertibility and integrability are part of the conclusion. Premise: Proposition 19, as `SharpEntryHyp` |
| (2.7) | [bulk:variation] | `variationTorus_target_of_fractional`, `planeVariation_of_torus` | `Spectral/VariationTorus.lean`, `Spectral/VariationPlane.lean` | split into parts: tori, from (2.6); plane, from tori |
| (2.8) | [eq:joint] | `regularScale_of_bulk` | `Statement/Corollaries.lean` | the three torus estimates need l ≥ e^{BM} (Section 3.1); the plane part is the same |
| (3.1) | [sp:torus] | `averaging_torus_le` | `Spectral/Averaging.lean` | stronger: constant 2, every Borel subset of ℝ, every M > 0 |
| (3.2) | [sp:density] | `lintegral_anchoredCount_eq`, `lintegral_anchoredCount_true` | `Count/DensityMass.lean` | the plane half, for every admissible radius test that may depend on the energy. Premises: a closed energy set and almost surely simple spectrum, for the total density also pure point spectrum. The torus half is not stated by itself (torus counts are defined with the factor l⁻²) |

**§35 [sec:volumerange]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (35.1) | [eq:range] | — | — | no Lean statement (Section 4.1) |
| (35.2) | [eq:time] | — | — | no Lean statement (Section 4.1) |
| (35.3) | [eq:terminal] | — | — | no Lean statement (Section 4.1) |
| (35.4) | [eq:good] | — | — | no Lean statement (Section 4.1) |
| (35.5) | [pr:time] | — | — | no Lean statement (Section 4.1) |
| (35.6) | [pr:row] | `restriction_row_bound`, `planeAtom_row_bound` | `Count/Restriction.lean`, `Count/PlaneAtom.lean` | only the restriction computation that follows (35.6): the bound for one coordinate of an eigenvector by the central row of an inverse. It is stated for any square, energy and field, on tori and on the plane |

**§36 [bulk:upper]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (36.1) | [intro:main] | `fractional_of_sharp` | `Statement/Fractional.lean` | stronger; see Proposition 23. Premise: Proposition 19, as `SharpEntryHyp` |
| (36.2) | [intro:budget] | `BudgetHyp`, `ctBudget_of_native'` | `Variation/Experiment.lean`, `Native/Budget.lean` | same two bounds, as a predicate; they are the conclusion of Proposition 26, which the theorem derives from `CtNativeOut`, the output of §40.4 |

**§37 [sec:channels]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (37.1) | [ph:scales] | `cellSide`, `candPeriod`, `markProb`, `shiftCut`, `totalCut`, `reserveVar` | `Transmission/Params.lean`, `Sampling/Scales.lean` | definitions, same values, for L_c, P_*, p_mark = σ, A_*, d_* and r. B_core = M^{3/20} has no name of its own: it is the parameter `B` of `profile_bounds` and `deform_choice` |
| (37.2) | [ph:clock] | `refSide`, `passTime` | `Transmission/Params.lean` | definitions of N and s_*, same values with B = 100; T, V, τ and the condition on C_N are written out where they are used |
| (37.3) | [ph:shift] | `shiftLaw`, `IsShiftCutoff` | `Scatter/Angular.lean` | definition; the cutoff is any function with the listed properties, and constants are chosen after it |
| (37.4) | [eq:SC1] | `redheffer_offLabel`, `copyMatrix_close`, `physCopyState_insert` | `Scatter/Copies.lean`, `Scatter/Physical.lean` | equivalent: closing one copy is the Redheffer step on a matrix over a fixed label set, in which closed copies stay as decoupled labels |
| (37.5) | [eq:SC3] | `energy_growth` | `Variation/Incident.lean` | the hypothesis is taken in the form (41.9), which contains it; the theorem is its consequence f̄(s) ≤ e^{4εs} f̄(0) |
| (37.6) | [eq:SC6] | `angular_moments`, `cauchy_gamma_sq`, `cauchy_gamma_four` | `Scatter/Angular.lean`, `Scatter/Haar.lean` | same, for b/A_* small; the last two theorems are the case without truncation, with exact values |
| (37.7) | [eq:SC9] | `closing_terms_le` | `Scatter/Drift.lean` | scalar form at one deterministic time, with explicit errors in place of o(1). Premises: (37.5), and the bounds of 1 − ω_i and p_i, the first outside an event of small probability |
| (37.8) | [ph:density] | `density_bounds`, `completion_recovers` | `Sampling/Density.lean` | equivalent; see Lemma 24 |
| (37.9) | [ph:average] | `exposed_average` | `Sampling/SpecAvg.lean` | stronger: constants 3 and 12, any exterior probes, any law of the strengths. The middle term 4δ E Tr Im G₀ is not stated |
| (37.10) | [ph:fourth] | `fourth_moment` | `Sampling/Fourth.lean` | stronger: every side divisible by P_*, at least 1000L_c, with log L ≤ M² |
| (37.11) | [ph:cost] | `resonance` | `Transmission/Resonant/Resonance.lean` | stronger; see Lemma 25 |
| (37.12) | [ph:g] | `carrierG_bounds` | `Transmission/Resonant/Carrier.lean` | same; the choice of the phase enters as two premises, lower bounds for the carrier at ±1 |
| (37.13) | [eq:Q2] | `profile_bounds` | `Transmission/Resonant/Profile.lean` | same bound, for the range 1 ≤ B ≤ L^{3/4} |
| (37.14) | [eq:SV3] | `profile_bounds` | `Transmission/Resonant/Profile.lean` | the final bound CB^{−1/10}, for the same range as (37.13); the dyadic sum in the middle is not stated. The bounds on the boundary that follow (37.14) are in the same theorem |
| (37.15) | [eq:Q3] | — | — | no Lean statement by itself; a step inside the proof of `deform_choice` (`Transmission/Resonant/Deform.lean`), which states the consequence used later (bounds for both inverses, two-sided comparison of profiles, change of potential) |
| (37.16) | [eq:W1] | `wavePacket_fun` | `Transmission/Resonant/WavePacket.lean` | definition, same |
| (37.17) | [eq:W2a] | `wave_packet` | `Transmission/Resonant/WavePacket.lean` | equivalent, with \|w\| ≤ 1 and constants uniform in the energy |
| (37.18) | [eq:W2] | `wave_packet` | `Transmission/Resonant/WavePacket.lean` | as (37.17) |
| (37.19) | [eq:W3] | `wave_packet` | `Transmission/Resonant/WavePacket.lean` | the lower bound c√r; the exact value in the middle is not stated |

**§38 [sec:boundary]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (38.1) | [eq:I1] | `weighted_estimate` | `Boundary/Weighted.lean` | equivalent, on the unnormalized box; invertibility is part of the event |
| (38.2) | [eq:I2] | `weight_compare` | `Boundary/Elementary.lean` | equivalent (squared form) |
| (38.3) | [eq:I3] | `shift_trace` | `Boundary/ShiftTrace.lean` | equivalent |
| (38.4) | [eq:I4] | `poly_sup_le_avg` | `Boundary/PolyNorm.lean` | stronger: any number of variables |
| (38.5) | [eq:I5] | `poly_ratio_sup` | `Boundary/PolyNorm.lean` | equivalent |
| (38.6) | [eq:I6] | `test_complement` | `Boundary/Tests.lean` | same, with the invertibility conditions explicit |
| (38.7) | [eq:I7] | `tests_weight` | `Boundary/Weighted.lean` | equivalent |
| (38.8) | [eq:I8] | `test_slice_length` | `Boundary/Tests.lean` | stronger: for every value of the conditioned variables |
| (38.9) | [eq:I9] | — | — | no Lean statement by itself; a step inside the proof of `test_weight_bound` (`Boundary/Slope.lean`), which states the end result of (38.9)–(38.14) |
| (38.10) | [eq:I10] | — | — | as (38.9) |
| (38.11) | [eq:I11] | — | — | as (38.9) |
| (38.12) | [eq:I12] | — | — | as (38.9) |
| (38.13) | [eq:I13] | — | — | as (38.9) |
| (38.14) | [eq:I14] | — | — | as (38.9) |
| (38.15) | [eq:I15] | — | — | no public Lean statement; a step inside the proof of `restore_shift` (`Boundary/Weighted.lean`), which states the consequence: for a set of shifts x of length at least h in [−h, h], ‖ΠH_x^{−1}Π‖ ≤ C(1 + m)/(ηh) |
| (38.16) | [eq:I16] | `schur_inv`, `schur_solve`, `layerSchur_eq` | `Boundary/Elementary.lean`, `Boundary/NullSet.lean` | equivalent, in block coordinates |
| (38.17) | [eq:I18] | — | — | no Lean statement; the numerical relation C(1+m)ξ^{−5} ≤ M^{5B₀+1} is used inside the proof of `gauss_layer` (`Boundary/GaussLayer.lean`), whose threshold is the right side |
| (38.18) | [eq:I19] | `gauss_layer` | `Boundary/GaussLayer.lean` | equivalent, for every layer of size m ≤ M^{1/4} |
| (38.19) | [eq:AC1] | `branch_bounds` | `Boundary/Branch.lean` | stronger: on the whole support, with explicit constants |
| (38.20) | [eq:AC2] | `boundary_estimate` | `Boundary/Marked.lean` | stronger: every exponent D_b > 0 |
| (38.21) | [eq:AC3] | `respMat`, `respRoot`, `respAmp`, `markedResp`, `markedG`, `markedAmp` | `Boundary/Response.lean`, `Boundary/MarkedResponse.lean` | definitions, same: `respMat` is the matrix before the inverse is taken, `respRoot` is g and `respAmp` is t; the vector u is written out in `respAmp`. The last three are the same objects for the marked branch |
| (38.22) | [eq:AC4] | `small_response` | `Boundary/Response.lean` | same; premise: the diagonal entries of A next to the root cell are at most 7 in absolute value |
| (38.23) | [eq:AC5] | `lower_transmission_fixed`, `lower_transmission` | `Boundary/Transmission.lean`, `Boundary/MarkedResponse.lean` | same, for a fixed and for an averaged root variable; the path through the shell is a premise, proved by `shell_path` |
| (38.24) | [eq:AC6] | `shell_response_bounds` | `Boundary/ShellMatrix.lean` | same, at zero jitter; the polynomial bounds of the inverses of T̂ and of its Schur complement are premises |
| (38.25) | [eq:AC8] | `deleted_arc` | `Boundary/DeletedArc.lean` | stronger: min(1, 1/(A_*\|G\|)) |
| (38.26) | [eq:AC9] | `shift_sum_tail` | `Boundary/DeletedArc.lean` | equivalent, for every subset of the copies |
| (38.27) | [eq:AC10] | `angular_relative`, `torus_incident`, `torus_incident_weighted` | `Boundary/Angular.lean`, `Comparison/AngularTorus.lean` | stronger: any law of the displacement; also on the torus, summed over candidates, and with a selection weight |
| (38.28) | [ph:angular] | `angular_total` | `Boundary/Angular.lean` | stronger: uniform in the two parameters |
| (38.29) | [ph:total] | `total_tail`, `complete_tv` | `Boundary/Completion.lean`, `Comparison/CompleteTV.lean` | stronger: any independent symmetric bounded shifts, with the second moment bound of (38.26) and the smallness of σ/A_* as premises; the second theorem is the total-variation form on the torus |

**§39 [sec:sampling]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (39.1) | [eq:SV6] | `scales_eventually` | `Sampling/Scales.lean` | equivalent, one statement for all parameter relations |
| (39.2) | [eq:SV9] | `branch_smooth` | `Sampling/CellDeriv.lean` | equivalent |
| (39.3) | [eq:SV10] | `quantile_transport` | `Sampling/Quantile.lean` | the first inequality, with the constant 4√(π/2), and the law of the corrected coordinate. The second inequality is not stated by itself; it is used inside the proof of `aux_sampling` (`Sampling/AuxSampling.lean`) |
| (39.4) | [eq:jointdensity] | `density_bounds` | `Sampling/Density.lean` | equivalent |
| (39.5) | [eq:SI1] | `insertion`, `bond_mass` | `Sampling/Insertion.lean`, `Comparison/BondMass.lean` | stronger: any regularization power and any error power. The first theorem is the local form on the square of radius 80L_c; the second is the form on the torus, for the neighbourhood of a bond and at the terminal clock time |
| (39.6) | [eq:SI2] | `insert_layer` | `Sampling/InsertUpper.lean` | equivalent |
| (39.7) | [eq:SI3] | `insert_upper` | `Sampling/InsertUpper.lean` | the first inequality; needs \|E\| ≤ 4 and damping between δ and 3 (Section 3.3). The factor e^{o(P)} is inserted where the bound is used; the matching lower bound is `insert_lower` (`Sampling/InsertLower.lean`) |
| (39.8) | [eq:SS1] | `two_phase` | `Sampling/TwoPhase.lean` | same |
| (39.9) | [eq:SS2] | `defectRatio` | `Sampling/TwoPhase.lean` | H(w): definition, same. The estimate has no public Lean statement; it is a step inside the proof of `two_phase` |
| (39.10) | [eq:SS3] | `defect_ratio` | `Sampling/TwoPhase.lean` | same |
| (39.11) | [eq:SS4] | `six_gauss_poly` | `Sampling/MultiAffine.lean` | same |
| (39.12) | [eq:SS5] | `eight_site` | `Sampling/EightSite.lean` | needs \|E\| ≤ 4 (Section 3.3) |
| (39.13) | [eq:SS6] | `cut_bond`, `bond_current` | `Sampling/Screening.lean`, `Comparison/CutBond.lean` | weaker in the error only: L^{−98} in place of CM⁴(1 + log(1/δ))⁸L^{−130}, with δ = L^{−300}; this is enough for (39.14). The relative strengths have any law in [0, 1] for which shifts of modulus at most 1 carry at least half of the mean. The second theorem, at the terminal clock time, allows any powers |
| (39.14) | [eq:SS7] | `screening` | `Sampling/Screening.lean` | same, with δ = L^{−300} |
| (39.15) | [eq:SV8] | `fourth_moment` | `Sampling/Fourth.lean` | the final bound, as (37.10); the middle term is not stated |

**§40 [ct:sec]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (40.1) | [ct:exposed] | `scatResolvent`, `scatMatrix`, `stdExposed` | `Scatter/Matrix.lean`, `Sampling/Exposed.lean` | definitions, same: the first two are the matrices, and `stdExposed` is the law of the potential and of the strengths under which they are read |
| (40.2) | [ct:times] | `markTime`, `obsTime`, `gridX_twoStage` | `Sharp/Volumes.lean`, `Grid/Observe.lean` | definitions of i and T_g, same; the theorem is the splitting of the variance at the first time that follows the formula. The values β_i and β_{T_g} have no name |
| (40.3) | [ct:real] | `ct_interval1`, `ct_interval2`, `ct_interval2_reg` | `Native/Interval1.lean`, `Native/Interval2.lean`, `Native/Interval2Reg.lean` | split into parts, on finite time grids: up to the first time (premise `SharpEntryHyp`), after it (premise: the conclusion of the first part), and with the regularization. The tests are the predicates `ContGood` (`Flow/Entrance.lean`) and, in the last part, `CtRegTests` (`Native/Contact.lean`), with constants chosen in the proof |
| (40.4) | [ct:shift] | `ct_shift` | `Native/Shift.lean` | same powers of b, with the constants 4 and 10; also the gap and the uniqueness of the perturbed root |
| (40.5) | [ct:fixednorm] | `ct_fixednorm_cell`, `ct_fixednorm_row` | `Native/FixedNorm.lean` | equivalent, in vector form |
| (40.6) | [ct:ward] | `ctRoot_exists_unique`, `root_ward` | `Native/Root.lean` | existence and uniqueness of the root: same. The identity is weaker: the diagonal entries of the first identity, which give the positivity of the root and the row bounds used for uniqueness. The matrix identity in both orders, at z = −i, is part of (40.8), `ct_full` |
| (40.7) | [ct:prob] | `CtNativeOut`, `ctNativeOut_of_sharp` | `Native/Defs.lean`, `Native/NativeOut.lean` | weaker: one event at the terminal time, namely \|ν_x\| + 1/Im ν_x > η_f^{−1/30} at some site x, has probability at most 3V_*^{−60} + Cη_f^{20}, in place of 2V_*^{−60} + O(η_f^{20}) for a failure of any test up to that time. §40.5 uses only this event, and the constant plays no role there. The failure at earlier times is treated inside the proof of `nativeOut_fixed` and `ctNativeOut_of_sharp` |
| (40.8) | [ct:full] | `ct_full` | `Native/TwoCopy.lean` | same |
| (40.9) | [ct:response] | `ct_response` | `Native/RegResponse.lean` | same: noise coefficients and drift |
| (40.10) | [ct:drift] | `ct_drift` | `Native/Drift.lean` | same |
| (40.11) | [ct:initial] | `ct_initial` | `Native/Initial.lean` | the final bound B ≤ β_i[y(i)] is a hypothesis of the theorem. The theorem concludes what the paper derives from it: 𝓔 ≤ CKV_* at the initial time for every 1-Lipschitz function, and J ≤ C. The bound is verified inside the proof of `ctNativeOut_of_sharp` (`Native/NativeOut.lean`) |
| (40.12) | [ct:joint] | `ct_joint` | `Native/Initial.lean` | same |
| (40.13) | [ct:moment] | `ct_moment` | `Native/Moment.lean` | the final bound −J + C; the middle term is not stated |
| (40.14) | [ct:variation] | `variation_decomp`, `variation_var1`, `ct_variation` | `Native/Variation.lean`, `Native/VariationPair.lean` | the two identities enter through `variation_decomp`, which expands the generator of 𝓔 with the first variation `variation_var1` (a definition) along the increment of 𝒯. The trace formula for D_z𝓔 is not stated by itself. `ct_variation` is the bound derived from them: the generator of 𝓔 is at most CV_*(1 + J) |
| (40.15) | [ct:pair] | `ct_pair` | `Native/Drift.lean` | more general: Hölder's inequality for any vector K in place of the row of L, with the factor (Σ c\|K\|²)^{1/2}, whose bound is inserted where the inequality is used |
| (40.16) | [ct:energy] | `ct_energy` | `Native/Energy.lean` | equivalent: on a grid, up to an error ε chosen before the mesh. The right side keeps the initial energy and moment, which (40.11), `ct_initial`, bounds by CKV_* |
| (40.17) | [ct:aux] | `CtNativeOut`, `nativeOut_fixed`, `ctNativeOut_of_sharp` | `Native/Defs.lean`, `Native/NativeOut.lean` | same: the energy bound in `CtNativeOut`, for the law at the terminal time, with integrability |
| (40.18) | [eq:HG1] | `ct_hg1` | `Native/TerminalHG.lean` | stronger: constant 12, every deterministic time u ≥ 0 |

**§41 [ph:sec]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (41.1) | [ph:terminal] | `small_energy` | `Profiles/SmallEnergy.lean` | see Proposition 27 |
| (41.2) | [eq:H4] | `close_rank_one` | `Variation/Closure.lean` | same, for a row with nonzero total weight and p ≤ 1/32 |
| (41.3) | [eq:SH5] | `close_U_moments` | `Variation/Closure.lean` | same (the reason given in the paper is corrected, Section 3.4) |
| (41.4) | [eq:SH6] | `log_weight_moments` | `Variation/LogWeights.lean` | more general scalar form |
| (41.5) | [eq:H6] | `entry_taylor` | `Variation/SingleEntry.lean` | same |
| (41.6) | [eq:SH7] | `entry_mean` | `Variation/SingleEntry.lean` | same, for a row with nonzero total weight and p ≤ 1/32 |
| (41.7) | [eq:H-ratio] | `triangle_excess` | `Variation/Triangle.lean` | same |
| (41.8) | [eq:SB1] | `varZ0`, `varZ1`, `varZplus`, `variations_le` | `Variation/VectorData.lean` | definitions, same; the theorem is the bound of the three quantities by d, stated after the formula |
| (41.9) | [eq:SB2] | `IncidentHyp`, `incident_power` | `Variation/Experiment.lean`, `Variation/Incident.lean` | same; the predicate and its proof for the experiment |
| (41.10) | [eq:SB5] | `markF`, `markM`, `markPhi`, `markV`, `markHH`, `markRR` | `Variation/VectorData.lean` | definitions, same |
| (41.11) | [eq:SB6] | `weighted_transfer` | `Variation/Transfer.lean` | stronger: the pointwise half holds for any vector data; the integrated half has (41.9) as premise |
| (41.12) | [eq:SB7] | — | — | no Lean statement by itself; a step inside the proof of `weighted_transfer` (`Variation/Transfer.lean`), for the data `transfer_Core` and `transfer_D` of one state |
| (41.13) | [eq:SB8] | — | — | as (41.12) |
| (41.14) | [eq:SB9] | — | — | as (41.12) |
| (41.15) | [eq:SB10] | — | — | as (41.12) |
| (41.16) | [eq:SB11] | `copy_identities` | `Variation/CopyData.lean` | same |
| (41.17) | [eq:SB12] | `copy_R_bound` | `Variation/CopyData.lean` | the final bound, for any set of candidates; the middle term is not stated |
| (41.18) | [eq:SB13] | — | — | no Lean statement; it is a case of (37.6), `angular_moments` |
| (41.19) | [eq:SB14] | `window_moments` | `Variation/Omitted.lean` | stronger: every real exponent n ≥ 2 and every radius |
| (41.20) | [eq:SB15] | `strong_link` | `Variation/StrongLinks.lean` | the condition, in scalar form; it is a premise of the theorem |
| (41.21) | [eq:SB16] | `strong_link` | `Variation/StrongLinks.lean` | stronger, in scalar form: every radius R ≤ 1 that satisfies the premises |
| (41.22) | [eq:SB17] | `omitted_triples` | `Variation/Omitted.lean` | equivalent, explicit constant |
| (41.23) | [eq:SB18] | `small_link_mean` | `Variation/Omitted.lean` | equivalent |
| (41.24) | [eq:SG1] | `scoreV0`, `scoreVstar`, `scoreV1or`, `scoreV1and`, `scoreVplus`, `scoreLstar` | `Variation/FirstVariation.lean` | definitions, same |
| (41.25) | [eq:SG2] | `frozen_first`, `frozen_generator`, `grid_lines` | `Variation/FrozenFirst.lean`, `Variation/FrozenGen.lean`, `Profiles/GridLines.lean` | same for the first line (`frozen_first`) and for both lines (`frozen_generator`). `grid_lines` integrates both lines along the grid; there the first line is weaker, with 𝓗 + 𝓡 in place of 𝓗. This suffices, since (42.17) bounds the sum 𝓗 + 𝓡 |
| (41.26) | [eq:SB20] | `first_variation`, `first_variation'` | `Variation/FirstVariation.lean`, `Variation/MixedTerms.lean` | stronger: any matrix and any vector data |
| (41.27) | [eq:SB21] | `mixed_aperture` | `Variation/MixedTerms.lean` | same |
| (41.28) | [eq:SB22] | `mixed_terms` | `Variation/MixedTerms.lean` | same |
| (41.29) | [eq:SB23] | `signed_identity` | `Variation/SignedTerms.lean` | same, as an algebraic identity |
| (41.30) | [eq:SB24] | `signed_terms` | `Variation/SignedTerms.lean` | one-sided: "costs at most" is a lower bound for the sum, the direction used in (41.25) |

**§42 [sec:profiles]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (42.1) | [eq:Y1] | `sphereLam`, `sphereTest` | `Profiles/Kernels.lean`, `Profiles/Sphere.lean` | definitions, same |
| (42.2) | [eq:Y2] | `sphere_identities` | `Profiles/Sphere.lean` | same |
| (42.3) | [eq:Y3] | `sphere_pair` | `Profiles/Sphere.lean` | same |
| (42.4) | [eq:Y7] | `sphere_centroid` | `Profiles/Sphere.lean` | stronger: any nonnegative matrix |
| (42.5) | [eq:Y9] | `sphere_drift` | `Profiles/SphereDrift.lean` | same, as an inequality for the generator with a bound on each jump |
| (42.6) | [eq:Y10] | `sphere_angular_cost` | `Profiles/SphereDrift.lean` | equivalent, with (41.9) as premise in place of (37.5) |
| (42.7) | [eq:Y11] | `sphere_terminal` | `Profiles/SphereEnds.lean` | same; the bound (40.18) at time T is a premise, and its constant is explicit |
| (42.8) | [eq:Y12] | `sphere_initial` | `Profiles/SphereEnds.lean` | same |
| (42.9) | [eq:LL2] | `local_aperture` | `Profiles/LocalAperture.lean` | stronger: no upper bound on the scale index |
| (42.10) | [eq:LL4] | `pairwise_order` | `Profiles/PairOrder.lean` | stronger: every pair of radii |
| (42.11) | [eq:LL5] | `centroid_lower` | `Profiles/LocalAperture.lean` | stronger: any nonnegative matrix and any set of rows |
| (42.12) | [eq:LL8] | `jump_variance` | `Profiles/JumpVariance.lean` | same |
| (42.13) | [eq:SG5] | `gKer` | `Profiles/GridExp.lean` | definition, same; for n = 0 it is g |
| (42.14) | [eq:SG10] | `test_martingale` | `Profiles/TestMartingale.lean` | equivalent, on the grid |
| (42.15) | [eq:FV2] | `score_aperture` | `Profiles/Scores.lean` | stronger: every increasing threshold with the growth condition |
| (42.16) | [eq:SG4] | `aperture_gen` | `Profiles/Scores.lean` | same |
| (42.17) | [eq:SG6] | `score_errors` | `Profiles/ScoreErrors.lean` | same |
| (42.18) | [eq:FV1] | `moving_threshold` | `Profiles/ThresholdBound.lean` | same, at one admissible choice of the exponent D_v |
| (42.19) | [eq:FV3] | `centroid_terms` | `Profiles/CentroidTerms.lean` | more general threshold |
| (42.20) | [eq:FV4] | `initial_selected` | `Profiles/InitialSelected.lean` | same |

**§43 [sec:entropy]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (43.1) | [eq:FC1] | `Experiment.retainExcess`, `active_aperture` | `Profiles/Retained.lean`, `Profiles/ApertureActive.lean` | same; the left side is a definition, and it stands in the bound of (43.2) in place of the number that bounds it |
| (43.2) | [eq:FC2] | `active_aperture` | `Profiles/ApertureActive.lean` | equivalent, with (41.9) as premise in place of (37.5) |
| (43.3) | [eq:FC3] | `low_row_linear`, `low_rows_omitted` | `Profiles/ApertureRows.lean` | stronger: any threshold in (0, 1] |
| (43.4) | [eq:FC4] | `signed_compare` | `Profiles/ApertureRows.lean` | stronger: any threshold in (0, 1] |
| (43.5) | [eq:FC5] | `sphere_grid_split`, `sphere_angular_cost` | `Profiles/ApertureTail.lean`, `Profiles/SphereDrift.lean` | split into parts: the identity along the grid, and the integral bound, which is (42.6) |
| (43.6) | [eq:FC6] | `sphere_drift`, `sqrate_split`, `sphere_tail` | `Profiles/SphereDrift.lean`, `Profiles/ApertureRows.lean`, `Profiles/ApertureTail.lean` | split into parts: the bound of the rate by a sum over rows, which is (42.5), and the splitting of that sum, for any threshold. The third theorem is the exponential tail that follows from it |
| (43.7) | [eq:FC7] | — | — | no Lean statement; a step inside the proof of `prefix_compare` (`Profiles/ApertureCompare.lean`) |
| (43.8) | [eq:FC8] | `prefix_compare` | `Profiles/ApertureCompare.lean` | same bounds; the two error variables are asserted to exist, jointly measurable, instead of being named |
| (43.9) | [eq:FC9] | — | — | no Lean statement; it is read off (42.11), `centroid_lower` (`Profiles/LocalAperture.lean`) |
| (43.10) | [eq:FE1] | `wEnergy`, `logL`, `entropyH`, `lossP`, `lossPmax` | `Variation/Links.lean`, `Profiles/EntropyLink.lean` | definitions, same; `lossPmax` is the variant with max(h_ik, A⁻¹) mentioned after the formula |
| (43.11) | [eq:FE2] | `profU`, `symWeight`, `profTail`, `Experiment.initB` | `Variation/Links.lean`, `Profiles/LinkWeights.lean` | definitions, same |
| (43.12) | [eq:FE3] | `entropy_link` | `Profiles/EntropyLink.lean` | stronger: also for one-sided weights and for the larger loss |
| (43.13) | [eq:FE6] | `cut_bounds` | `Profiles/EntropyCut.lean` | stronger: any spreading kernel |
| (43.14) | [eq:FE7] | `two_leg` | `Variation/Links.lean` | same, for any points of a Euclidean space |
| (43.15) | [eq:FE8] | `cut_moments` | `Profiles/EntropyCut.lean` | stronger: any spreading kernel |
| (43.16) | [eq:FE9] | `entropy_gen` | `Profiles/EntropyGen.lean` | same, in every state with ω_i ≥ 1/2 and p_i ≤ 1/32 |
| (43.17) | [eq:FE11] | — | — | no Lean statement; a step inside the proof of `entropy_gen` (`Profiles/EntropyGen.lean`) |
| (43.18) | [eq:FE12] | `entropy_var` | `Profiles/EntropyVar.lean` | same, for any entry functions with bounded logarithmic derivatives |
| (43.19) | [clock:linear] | `clock_linear` | `Profiles/EntropyVar.lean` | the final bound; the middle term is not stated |
| (43.20) | [eq:FE13] | `entropy_var_avg` | `Profiles/EntropyVar.lean` | same |
| (43.21) | [eq:FF1] | `profPsi`, `profU`, `oneWeight`, `Experiment.initB`, `clipDelta` | `Variation/Links.lean`, `Profiles/ClipKernel.lean`, `Profiles/LinkWeights.lean` | definitions, same; D_w is `wEnergy` for the weight `oneWeight`, and E_i is written out |
| (43.22) | [eq:FF2] | `clip_weak` | `Profiles/ClipWeak.lean` | stronger: one choice of copies and mesh serves all profiles, events and radii |
| (43.23) | [eq:FF3] | `lam_conv_le`, `clipG_prev` | `Profiles/ClipKernel.lean` | stronger: at every point of the plane |
| (43.24) | [eq:FF4] | `centroid_tagged` | `Profiles/ClipKernel.lean` | same |
| (43.25) | [eq:FF5] | `clipV_spread` | `Profiles/ClipKernel.lean` | same |
| (43.26) | [eq:FF6] | `clipV_spread` | `Profiles/ClipKernel.lean` | same |
| (43.27) | [eq:FF7] | `dyadic_sums` | `Profiles/ClipEntropy.lean` | same, constant 1024, for every complex matrix. The variants with the length weight min(w(r), w(L₀)), mentioned after the formula, are not stated: the proofs of `clip_gen` and `clip_transfer` use the form without truncation |
| (43.28) | [eq:FF8] | `clipLam`, `clipEntry`, `clipF` | `Profiles/ClipEntropy.lean` | definitions, same |
| (43.29) | [eq:FF9] | `clip_gen` | `Profiles/ClipGen.lean` | the form before averaging: a bound in every state and at every centre, with explicit errors. Averaging over the grid and the event, inside the proof of `clip_weak`, gives the formula |
| (43.30) | [eq:FF11] | `clip_entry` | `Profiles/ClipEntry.lean` | same |
| (43.31) | [eq:FF12] | `clip_var` | `Profiles/ClipVar.lean` | stronger: fewer conditions on the profile |
| (43.32) | [eq:FF14] | `clipLT` | `Profiles/ClipEntropy.lean` | definition, same |
| (43.33) | [eq:FF15] | `clip_triangle` | `Profiles/ClipTransfer.lean` | same |
| (43.34) | [eq:FF16] | `clipLT_bounds` | `Profiles/ClipEntropy.lean` | same |
| (43.35) | [eq:FF17] | — | — | no Lean statement; a step inside the proof of `clip_transfer` (`Profiles/ClipTransfer.lean`) |
| (43.36) | [eq:FF18] | `clip_gain` | `Profiles/ClipTransfer.lean` | the gain after averaging over a row, which is what (43.36) is used for; it is stated in place of the pointwise pair of bounds |
| (43.37) | [eq:FF19] | `clip_gen`, `clip_transfer` | `Profiles/ClipGen.lean`, `Profiles/ClipTransfer.lean` | split into parts, in every state and at every centre: the first theorem bounds the generator by the sum over triangles, the second bounds that sum. Every constant may depend on the two parameters a and C₀ of the test, as in (43.22) |

**§44 [sec:local]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (44.1) | [eq:FS1] | `fsQ`, `fsPsi`, `fsE`, `fsL`, `FSData.FF` | `Variation/Links.lean`, `Profiles/SpatialRows.lean` | definitions, same |
| (44.2) | [eq:FS2] | `SpatialHyp`, `offset_select` | `Profiles/SpatialStrong.lean`, `Profiles/OffsetSelect.lean` | assumption of §44: a field of the predicate, and the theorem that supplies it in §45.2.6 |
| (44.3) | [eq:FS3] | `SpatialHyp`, `spatial_inputs` | `Profiles/SpatialStrong.lean`, `Profiles/SpatialStepInputs.lean` | assumption of §44: a field of the predicate; supplied by §45.2.7 up to an error 𝓑^{−5} |
| (44.4) | [eq:FS4] | `SpatialHyp`, `spatial_inputs` | `Profiles/SpatialStrong.lean`, `Profiles/SpatialStepInputs.lean` | as (44.3) |
| (44.5) | [eq:FS5] | `SpatialHyp`, `spatial_inputs` | `Profiles/SpatialStrong.lean`, `Profiles/SpatialStepInputs.lean` | as (44.3) |
| (44.6) | [eq:FS-variation] | `fsVar`, `FSData.Zavg` | `Profiles/SpatialRows.lean` | definitions, same |
| (44.7) | [eq:FS6] | `spatial_lower` | `Profiles/SpatialLower.lean` | same: along every sequence of steps with the assumptions, D⟨𝒵⟩ ≥ c𝓕 eventually |
| (44.8) | [eq:FS7] | `tagged_charge`, `offset_integral` | `Profiles/SpatialRows.lean` | split into its two factors, joined in the proof of (44.10) |
| (44.9) | [eq:FS8] | `testAt_rows` | `Profiles/SpatialTest.lean` | weaker: the inequality only, not the middle identity; only the inequality is used |
| (44.10) | [eq:FS9] | `centroid_small`, `annulus_reverse` | `Profiles/SpatialStrong.lean` | same, under the assumption made for contradiction with (44.7), D⟨𝒵⟩/𝓕 → 0 (first line only). The assumption is also a premise of the theorems named for (44.14)–(44.19) |
| (44.11) | [eq:FS10] | `FSData.GroupHyp`, `spatial_groups` | `Profiles/SpatialProduct.lean`, `Profiles/SpatialGroups.lean` | the assumptions on groups, and the theorem that builds the groups |
| (44.12) | [eq:FS11] | `product_estimate`, `spatialLines_fibre` | `Profiles/SpatialProduct.lean`, `Profiles/SpatialLines.lean` | an assumption on U: it is a premise of the first theorem. The second theorem proves it for the U used in (44.19), with the constant 16 |
| (44.13) | [eq:FS12] | `product_estimate` | `Profiles/SpatialProduct.lean` | the second line for the real part only, which is what is used; error bounds explicit |
| (44.14) | [eq:FS13] | `strong_links` | `Profiles/SpatialLinks.lean` | same |
| (44.15) | [eq:FS14] | `reverse_portion`, `reverse_portion_near` | `Profiles/SpatialReverse.lean` | same |
| (44.16) | [eq:FS15] | `unif_targets` | `Profiles/SpatialReverse.lean` | same |
| (44.17) | [eq:FS16] | `forward_portion`, `spatial_portions` | `Profiles/SpatialReverse.lean`, `Profiles/SpatialPortions.lean` | same; the second theorem states the outcome for all three portions, which §44.1.5 uses |
| (44.18) | [eq:FS17] | `spatial_groups` | `Profiles/SpatialGroups.lean` | equivalent; the groups overlap a bounded number of times |
| (44.19) | [eq:FS18] | `spatial_lines` | `Profiles/SpatialLines.lean` | equivalent, summed over the blocks of the groups; the last clause also bounds the first sum by the near part of the test of §44.1.6 |

**§45 [sec:iteration]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (45.1) | [eq:FA1] | `BudgetHyp`, `ExpInputs'`, `gate_parameters_eventually`, `padBound_box` | `Variation/Experiment.lean`, `Profiles/Retained.lean`, `Transmission/Params.lean`, `Profiles/PadBound.lean` | split into parts. The bounds for f̄(0) and for the box are the premise `BudgetHyp`, supplied by Proposition 26. The fourth moment and the bound for ε are fields of `ExpInputs'`, proved in `phys_inputs` (`Profiles/SmallEnergy.lean`). The two theorems are numerical: 9P ≤ K and 100(log K)⁴ ≤ 201(log M)⁴ for large M, and Ce^{−201(log M)⁴} ≤ 𝓑^{−10}, which turns the box bound into the power of 𝓑 used in (45.8) |
| (45.2) | [ph:inputs] | `padBound_fsup`, `ct_hg1` | `Profiles/PadBound.lean`, `Native/TerminalHG.lean` | split into parts: the first bound is `padBound_fsup`; the second is immediate from the definition of 𝔣; the third is `ct_hg1`, the theorem of (40.18), at time T |
| (45.3) | [ph:sphere] | `Experiment.retainJ` | `Profiles/Retained.lean` | definition, same, read at grid times |
| (45.4) | [eq:FA2] | `Experiment.retainA`, `stageG`, `topIndex` | `Profiles/Retained.lean`, `Transmission/StageSum.lean` | definitions, same |
| (45.5) | [eq:FA3] | — | — | no Lean statement; a step inside the proof of `pad_bound` |
| (45.6) | [ph:pad] | — | — | as (45.5) |
| (45.7) | [ph:excess] | — | — | as (45.5) |
| (45.8) | [eq:FA4] | `pad_bound`, `pad_bound'` | `Profiles/PadBound.lean` | stronger: any constant above a threshold; the second theorem lets the response depend on the input |
| (45.9) | [eq:FA5] | `reverse_bound'` | `Profiles/ReverseBound.lean` | same |
| (45.10) | [ph:reverse] | `reverseBound_drift` | `Profiles/ReverseBound.lean` | weaker: one inequality in place of the equality, with explicit errors. The energy f̄(T) is at most twice the integrated loss of the retained rows, plus the terms of the sphere test at the two end points and the errors. (45.9) uses only this direction |
| (45.11) | [eq:FL2] | `stageExcess` | `Transmission/StageSum.lean` | definition, same (with 0 inserted in the maximum) |
| (45.12) | [ph:halve] | `stageWidth` | `Transmission/StageSum.lean` | the definition D_H = √(KH), which `stageWidth`, the width of (45.13), contains. The two inequalities are not stated by themselves |
| (45.13) | [eq:FA6] | `halving_step'` | `Profiles/Halving.lean` | weaker: the two width constants are chosen after the floor H_fin; enough for §45.3 |
| (45.14) | [eq:FL5] | `moveQ`, `moveZ`, `moveD`, `moveCen`, `moveEnergy` | `Profiles/KernelShift.lean` | definitions, same |
| (45.15) | [eq:FL6] | `move_lower` | `Profiles/MovingWeights.lean` | stronger: in every state, with a weight |
| (45.16) | [eq:FL7] | `kernel_shift_replace` | `Profiles/KernelShift.lean` | same |
| (45.17) | [eq:FL8] | `kernel_shift_sphere` | `Profiles/KernelShift.lean` | same |
| (45.18) | [eq:FL9] | `kernel_shift_small` | `Profiles/KernelShift.lean` | the final bound; the middle term is not stated |
| (45.19) | [eq:FL10] | `kernel_shift_large` | `Profiles/KernelShift.lean` | the final bound, as C(1 + log N)𝓑^{−100}d; the middle term is not stated |
| (45.20) | [eq:FL11] | `move_centroid_row` | `Profiles/MovingCentroid.lean` | same |
| (45.21) | [eq:FL12] | `move_sums` | `Profiles/MovingCentroid.lean` | same |
| (45.22) | [eq:FL13] | `move_centroid` | `Profiles/MovingCentroid.lean` | stronger: in every state, with a weight |
| (45.23) | [eq:FL14] | `moving_energy` | `Profiles/MovingEnergyStep.lean` | equivalent, on the grid |
| (45.24) | [eq:FL15] | `offset_select` | `Profiles/OffsetSelect.lean` | premise of the theorem, in a weaker form |
| (45.25) | [eq:FL16] | `offset_select` | `Profiles/OffsetSelect.lean` | weaker: cZρ ≤ 𝓕 without the middle bound cZC(u₀), which serves only for (45.27); the lower bound for 𝓕 is 𝓑^{−4} in place of 𝓑^{−3}, and (44.2) asks for no more. The third part is in the form used in (44.2) |
| (45.26) | [eq:FL17] | `FSData.chi`, `FSData.Zavg`, `moveStep` | `Profiles/SpatialRows.lean`, `Profiles/KernelShift.lean` | definitions, same: the threshold r_*(s) is written in `FSData.chi`, 𝒱 is `FSData.Zavg`, and `offset_select` reads both at the step `moveStep` with the offset u₀ + Z |
| (45.27) | [eq:FL18] | `offset_select` | `Profiles/OffsetSelect.lean` | weaker: only the second bound, for D[𝒱]/𝓕, with the error 𝓑^{−4}. The first bound, for [𝒱], is not stated; §45.2.7 uses only the second |
| (45.28) | [eq:FL19] | `fl_compose` | `Profiles/Halving.lean` | a premise of the theorem, in the form D[𝒱] ≤ (C/U + 𝓑^{−4})𝓕 with U → ∞; the conclusion is a contradiction |
| (45.29) | [eq:FL21] | `spatial_inputs`, `fl_crowd_ratio` | `Profiles/SpatialStepInputs.lean`, `Profiles/Halving.lean` | split into parts: the bound, a clause of the first theorem, and its comparison with 𝓕 |
| (45.30) | [eq:FL20] | — | — | no Lean statement; a step inside the proof of `spatial_inputs` (`Profiles/SpatialStepInputs.lean`), which states the consequence: the term C√(𝓕[𝒱]) in the bound for the annulus |
| (45.31) | [eq:FA8] | — | — | no Lean statement by itself; the sum over heights is carried out inside the proof of `small_of_halving` (`Profiles/StageAssembly.lean`), which states the conclusion f̄(T) ≤ ε₀ |

**§46 [sec:comparisonfinal]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (46.1) | [ph:contract] | `annulus_contract` | `Comparison/Annulus.lean` | see Lemma 28 |
| (46.2) | [ph:cut] | `inner_cut` | `Comparison/InnerCut.lean` | same |
| (46.3) | [eq:KC5] | `mask_energy` | `Comparison/InnerCut.lean` | same |
| (46.4) | [ph:screen] | `screen_step`, `comparison_scales_eventually`, `screen_band` | `Comparison/ScreenBand.lean`, `Comparison/Geometry.lean` | split into parts, for the starting law: the first theorem is the first line; the last inequality of the second line, with 3P in place of 2P + o(P), is a clause of the second theorem. Along the outer clock only the bound for the absorption that results from the iteration is stated (`screen_band`) |
| (46.5) | [eq:KC9] | — | — | no public Lean statement by itself. It is the case of (37.9), `exposed_average` (`Sampling/SpecAvg.lean`), used inside the proofs of `outer_block` and `two_copies`. The quantity ‖S_δ − S‖² is the definition `twoCopies_dist` (`Comparison/TwoCopies.lean`) |
| (46.6) | [ph:outer] | `outer_block` | `Comparison/OuterBlock.lean` | same |
| (46.7) | [eq:KC8] | `cut_response` | `Comparison/CutResponse.lean` | same |
| (46.8) | [ph:copies] | `two_copies` | `Comparison/TwoCopies.lean` | same |
| (46.9) | [eq:SD3] | `redheffer`, `redheffer_mem_unitaryGroup`, `one_sub_normSq_redheffer_self`, `redheffer_transpose` | `Transmission/Redheffer.lean` | same: the transform, its unitarity, the diagonal identity and symmetry |
| (46.10) | [eq:SD1] | `select_bounds` | `Comparison/Selection.lean` | same |
| (46.11) | [eq:SD4] | `annulus_drift`, `passGen_energy_le` | `Comparison/DataDrift.lean`, `Comparison/PassDrift.lean` | the final inequality, for one copy; the middle identity is not stated. The second theorem is the sum over all copies |
| (46.12) | [eq:SD5] | `pass_transmission` | `Comparison/Passes.lean` | same, with any constant η > 0 in place of Cεs_*, which tends to 0 |
| (46.13) | [eq:SD6] | `pass_transmission` | `Comparison/Passes.lean` | same: the second bound of the theorem, with the error CN^{−8000} (B = 100) and one coupling for all z. The growth of the energy in one pass, used before it, is `pass_growth_eventually` and, with a selection weight, `pass_growth_weighted` (`Comparison/PassGrowth.lean`) |
| (46.14) | [eq:SD7] | `disk_integral_bounds`, `disk_strip_bound`, `disk_small_bound`, `disk_small_bound_paper` | `Transmission/DiskIntegral.lean` | split into parts; the small part with the explicit rate Cθ^{1/8} |
| (46.15) | [ph:reference] | `reference_moment` | `Comparison/Reference.lean` | same, at exponent 1/8 with the power N^{−25} |
| (46.16) | [eq:KC17] | `mask_iteration` | `Comparison/Iteration.lean` | same, with the power N^{−101} |
| (46.17) | [eq:KC18] | `pair_fracMoment` | `Transmission/PairMoment.lean` | equivalent |
| (46.18) | [eq:KC21] | — | — | no Lean statement; the pointwise bound is a step inside the proof of `twoCut_decay` (`Transmission/TwoCut.lean`). That theorem, for every real energy, and `reference_twoCut` (`Comparison/Reference.lean`) state its consequence, the decay of the fractional moment |
| (46.19) | [eq:KC20] | `oneVar_comparison` | `Transmission/PairMoment.lean` | same |

**§48 [sec:window]**

| no. | TeX label | Lean | file | relation |
|---|---|---|---|---|
| (48.1) | [win:scales] | `scale_window_comparable` | `Count/WindowScales.lean` | same, for every real energy |
| (48.2) | [win:den] | `torusDensity_of_shortField`, `windowMass_of_torus` | `Count/WindowDensity.lean`, `Count/WindowMass.lean` | split into parts: tori of side l ≥ e^{BK_E}, from (48.3), and the plane, from the count for tori |
| (48.3) | [win:short] | `ShortFieldHyp`, `shortFieldHyp_of_clean` | `Count/DensityDefs.lean`, `Count/ShortField.lean` | same; a predicate and its proof |
| (48.4) | [win:stop] | `obsTime`, `spectralEntry_rows` | `Sharp/Volumes.lean`, `Sharp/SpectralEntry.lean` | S: definition, same. The bound for ℓ, with the exponent 3/8 + 1/100, is among the parameter relations of the theorem. β_S has no name |
| (48.5) | [win:physical] | `RowTarget`, `rowTarget_of_spectral` | `Count/PlaneAtom.lean`, `Count/RowPhysical.lean` | weaker: the row of the centre only; it is the only row used. Premise: Proposition 19, as `SharpSpectralHyp` |
| (48.6) | [win:bad] | — | — | no Lean statement; the union bound inside the proofs of `smallState_density_le` (`Count/SmallState.lean`) and `planeSmall_lintegral_le` (`Count/SmallPlane.lean`) |
| (48.7) | [win:atom] | `restriction_atom_sq_le`, `planeAtom_sq_le` | `Count/Restriction.lean`, `Count/PlaneAtom.lean` | the final bound, on tori and on the plane; the middle term is not stated |
| (48.8) | [win:smallmass] | `smallState_density_le`, `planeSmall_lintegral_le` | `Count/SmallState.lean`, `Count/SmallPlane.lean` | the final bound, on tori and on the plane, as 3V^{−28}, which gives the form of the paper; the middle terms are not stated |
| (48.9) | [win:largemass] | `largeState_density_le`, `torusLarge_of_variation`, `planeLarge_lintegral_le`, `largeMassPlane_of_variation` | `Count/LargeState.lean`, `Count/TorusCount.lean`, `Count/LargePlane.lean` | split into parts. On tori, the first theorem is the explicit bound that corresponds to the third expression. On the plane, `planeLarge_lintegral_le` is the first inequality, count ≤ 2 Σ variation. The two theorems named `…_of_variation` give the final bound for the count, before division by 𝒩, as C exp(−e^{cK_E})h(E)²/M, from (2.7) |

## 3. Differences

### 3.1 The main statements

| place | paper | Lean | why |
|---|---|---|---|
| (2.8) [eq:joint] on tori | the density bound and the ratio of densities are displayed for Λ = ℤ² or a torus; a lower bound l ≥ e^{BM} is mentioned for the last estimate only | all three estimates are stated for l ≥ e^{BM} | the condition is needed for all three. On the torus of side 1 the only eigenvalue is 4 + v_0/√M, so for I = [1, 2] the density is at most e^{−2M} and is not bounded below. The proof by covering, which the paper indicates, needs the condition in the same way |
| fixed intervals, density | "the densities … divided by the total density" | the total density is also bounded below by a constant c_J > 0 | the proof gives it; the quotient then has a meaning without a convention |
| fixed intervals, the interval | any fixed interval J ⊂ I_κ of positive length | closed intervals [α, β] | for an open or half-open J the counts differ from those of its closure only when an end point is an eigenvalue. This has probability zero on a torus and expected anchored count zero on the plane; it is not stated in Lean |
| (2.6) [bulk:fractional] | the bound of the moment | also: H_l − v is invertible almost surely, and the moment is integrable | without these clauses the Lean formula could hold because of a junk value |
| (2.5) [bulk:counts] | counts of eigenpairs | random variables that agree almost surely with the count of every simple eigenbasis, with integrability of the total | the paper leaves the measurability and the choice of eigenvectors implicit |
| spectral measures of H_∞ | the functional calculus of the self-adjoint operator | the family of complex measures whose Stieltjes transforms are the square-summable solutions of (H − z)g = δ_x, Im z ≠ 0 | this determines the measures (`isSpectralKernel_unique`), and they exist for every potential (`isSpectralKernel_spectralKernel`); no domain of H_∞ has to be named |
| (2.5) [bulk:counts] on the plane | quotients | products, for example 𝒩_s ≤ C e^{−cK_E}𝒩 | equivalent, because 0 < 𝒩 < ∞ is asserted |

### 3.2 The numbered results of §§36–46

| result | paper | Lean | why it suffices |
|---|---|---|---|
| Proposition 19 [prop:sharp], as used in §40 [ct:sec] | a deterministic time j with the values (23.3) [sharp:times]; on an enlarged history the reference matrix equals the native one, and (23.4) [re:data] holds with probability at least 1 − V_*^{−60} | `SharpEntryHyp`: for any accuracy ε and any factor R there is a time j with R log M ≤ j ≤ C_κ M D^{−.0001}, and a measurable set of native potentials at time j on which the data hold, with the same probability | weaker, since the exact value of j and the history are not part of the statement; §40 uses only log M ≪ j ≪ P/log M and the law of the native potential at time j |
| Proposition 19 [prop:sharp], as used in §48 [sec:window] | the same, with the volume of the spectral estimate | `SharpSpectralHyp`: the same form, for every centre E ∈ I_κ and every test energy u with \|u − E\| ≤ 2(a+1)/K_E | as above; §48.2 [win:row] starts from this time |
| Proposition 23 [intro:thm] | \|v\| ≤ 4 − κ, moments of the inverse | `fractional_of_sharp`: \|v\| ≤ 4 − κ/2, all tori, with invertibility and integrability | stronger |
| Lemma 24 [ph:law], densities | errors e^{o(P)} | `density_bounds`: for every ε > 0 there is M₀ with e^{εP}; almost every coordinate | the meaning of o(P); exceptional null sets do not change a law |
| Lemma 24 [ph:law], item 1 | a coupling of the Gaussian potential with the exposed law | `aux_sampling`: an explicit measurable map of independent Gaussian and uniform variables whose image is within total variation V_* e^{−10000P} of the exposed law | a coupling and a bound in total variation are equivalent, and only events and bounded functions are compared |
| Lemma 24 [ph:law], item 2 | the averaged bound for the angular means | `torus_incident` and `incident_power`, from `angular_relative` | stated on the torus, summed over the candidates |
| Lemma 24 [ph:law], item 3 | constants C | `exposed_average`: constants 3 and 12, with exterior probes and any law of the strengths | stronger |
| Lemma 24 [ph:law], item 4 | the fourth moment on the two tori | `fourth_moment`: every side divisible by P_*, at least 1000L_c, with log L ≤ M² | stronger |
| Lemma 25 [ph:resonance] | at each energy of the bulk | `resonance`: one choice of C, c, M₀ for all \|E\| ≤ 4 − κ/2, and \|E − a\| ≤ 4 − κ/4 for the constant potential a | stronger; the added inequality is used to stay inside the free band |
| Proposition 26 [ct:budget] | the bounds (36.2) [intro:budget] for the exposed law | `ctBudget_of_native'`: the same bounds, from the conclusion of (40.7) [ct:prob] and (40.17) [ct:aux]; `ctNativeOut_of_sharp` supplies it | the two steps of §40, separated. The constants are C_in = π²(C_s + 1) and C_box = 2π²(C_s + 1), C_s the constant of (40.7) [ct:prob] |
| Proposition 27 [ph:small] | the bounds (36.2) [intro:budget] are part of the setting | `small_energy`: same conclusion, with (36.2) [intro:budget] as a premise at C′_box = 1, A₀ = 201 | these are admissible values of the parameters in §45.1.1, and Proposition 26 [ct:budget] gives the premise; `small_energy_split` is the form for the splitting of the strengths used in §46 |
| Lemma 28 [ph:annulus] | error CN^{−B−1} | `annulus_contract`: B = 100, so the error is C₇N^{−101} | same; 100 is the value of B in (37.2) [ph:clock] |

### 3.3 Conditions made explicit

| place | condition in Lean | reason |
|---|---|---|
| (39.7) [eq:SI3] | \|E\| ≤ 4 and damping between δ and 3 | the constant is not uniform for unbounded energy: the damped mass of a truncated exterior solution grows like E². The paper applies the bound only in the bulk |
| (39.12) [eq:SS5] | \|E\| ≤ 4 | the constant of the eight-site identity depends on a bound for the energy; the paper applies it in the bulk |
| `ShellPathHyp`: §38 [sec:boundary], §40 [ct:sec], §41 [ph:sec], §45 [sec:iteration], §46 [sec:comparisonfinal]. `CellAdmissible`: §37 [sec:channels], §39 [sec:sampling], §40 [ct:sec], §41 [ph:sec], §45 [sec:iteration], §46 [sec:comparisonfinal] | the path through the shell of §37.5 is a premise (`ShellPathHyp`), and the cell data are assumed to be admissible (`CellAdmissible`) | both are proved, by `shell_path` (`Anderson2D/Transmission/Resonant/Concat.lean`) and `cellChoice_exists` (`Anderson2D/Comparison/SplitCell.lean`). The premises only separate the sections |
| §§41–45 | the bound (41.9) [eq:SB2] is a premise (`IncidentHyp`) for every number of copies | proved by `incident_power` |
| §44 [sec:local] | the assumptions (44.2) [eq:FS2]–(44.5) [eq:FS5] are the predicate `SpatialHyp` | supplied by `offset_select` and `spatial_inputs` |
| random matrices | "almost surely invertible" is written wherever an inverse occurs | the paper leaves this implicit |

### 3.4 Weaker forms that are enough

| place | Lean form | why it suffices |
|---|---|---|
| text after (37.14) [eq:SV3] (`profile_bounds`) | the lower bound at the corner has the factor L^{−1} absorbed in the exponential | it is only compared with other exponentials of the same type |
| (39.13) [eq:SS6] (`cut_bond`) | the error is L^{−98} in place of CM⁴(1 + log(1/δ))⁸L^{−130} | summed over at most 2L² bonds it stays far below the error L^{−80} of (39.14) [eq:SS7] |
| (40.6) [ct:ward] | the diagonal entries of the first identity | they give the positivity of the root and the row bounds for uniqueness; where the full matrix identity is used, it is in (40.8) [ct:full] |
| (40.7) [ct:prob] | one event at the terminal time, with the constant 3 in place of 2 | §40.5 compares the terminal scattering matrix with the exposed law on this event only; the constant plays no role |
| (41.25) [eq:SG2], integrated along the grid (`grid_lines`) | the first line has 𝓗 + 𝓡 in place of 𝓗 | (42.17) [eq:SG6] bounds the sum 𝓗 + 𝓡 |
| (41.30) [eq:SB24] | "costs at most" is read as a lower bound for the sum, not as a bound of its absolute value | (41.25) [eq:SG2] is a lower bound for the generator |
| remark after (43.27) [eq:FF7] | the variants with the truncated length weight are not stated | the proofs use the form without truncation |
| (44.9) [eq:FS8] | the inequality, without the middle identity | (44.10) [eq:FS9] uses the inequality |
| (44.13) [eq:FS12] | the second line for the real part | §44.1.5 adds real parts |
| (45.10) [ph:reverse] | one inequality in place of the equality | (45.9) [eq:FA5] uses this direction |
| (45.13) [eq:FA6] | the two constants of the width are chosen after the floor H_fin | in §45.3 [sec:Sum] the floor is fixed before the widths are summed |
| (45.25) [eq:FL16] | cZρ ≤ 𝓕 without the middle bound cZC(u₀); 𝓑^{−4} in place of 𝓑^{−3} | the middle bound serves only for (45.27) [eq:FL18]; (44.2) [eq:FS2] asks for 𝓑^{−4} |
| (45.27) [eq:FL18] | only the bound for D[𝒱]/𝓕 | §45.2.7 [step:FL7] uses only this bound |
| (46.11) [eq:SD4] | the final inequality, without the middle identity | (46.12) [eq:SD5] and (46.13) [eq:SD6] use the inequality |
| (48.5) [win:physical] | the row of the centre of the window only | the restriction argument of §48.3 uses that row |

### 3.5 General conventions, by section

The following changes of form occur in many statements and do not change their content.

**All of §§36–48.** An error o(1), o(P) or "≪" is written "for every ε > 0 there is M₀ such that for M ≥ M₀". Constants are chosen in the order in which the paper chooses them, and the order is visible in the quantifiers. Expectations of nonnegative quantities are upper integrals, so that integrability is not needed to state a bound. Distances on the torus are max distances; the graph distance differs by at most a factor 2.

**§3 [sec:spectral] and §47 [sp:sec].** Statements that the paper proves for large M hold for every M > 0 when the proof does. The almost sure assertions are derived from (2.7) [bulk:variation] at one fixed M. Limits along tori are taken over centred tori, on one probability space.

**§37 [sec:channels].** A closed copy stays in the matrix as a decoupled label, so that all states are matrices on one index set. Closing several copies at once is one Schur formula, which gives the independence of the order of closing. Constants that depend on the cutoff χ are chosen after χ.

**§38 [sec:boundary].** Estimates on boxes are stated for the uniform and for the Gaussian law of the corners, on the unnormalized box. Exponents that the paper calls "large" are explicit, for example 5D_b + 2 in (38.20) [eq:AC2].

**§39 [sec:sampling].** Smoothness of densities is stated for finitely many derivatives with explicit constants. Laws of cells may be sub-probability laws where only upper bounds are used.

**§40 [ct:sec].** The Gaussian evolution is a Gaussian walk on a finite grid of times, and suprema over time are maxima over the grid. An additive error ε is chosen before the mesh. The variance at time s is exactly that of the paper at the grid times.

**§41 [ph:sec]–§45 [sec:iteration].** The evolution in the number of copies is stated at finitely many times s_0 < … < s_n of the clock. For every η > 0 there are a number of copies n₀ and a mesh h₀ beyond which the estimate holds with the additive error η; this replaces the errors o(1) as the number of copies tends to infinity. Integrals over the clock are sums over the grid. Events are jointly measurable in the sample and the spatial variable. Mean values may be taken with a sub-probability law of the potential.

**§46 [sec:comparisonfinal].** The exponent B of the paper is 100, and error terms are explicit powers of N. Selection by an event that is known at the start of a pass is a weight that is fixed during the pass.

**§48 [sec:window].** Exceptional events are replaced by measurable events that contain them. The bounds (48.8) [win:smallmass] and (48.9) [win:largemass] are stated before division by 𝒩, for the counts and, on the plane, for the mean of the anchored counts.

### 3.6 Corrections to the text of the paper

None of these affects a stated result. The Lean proof uses the corrected form.

| place | correction |
|---|---|
| §2 [sec:intro], fixed intervals (TeX 307) | the cover of J by windows with end points at the ends of J is made with a = 1/2. For a > 1 the map E ↦ E − a/K_E is not monotone near 0, so that the choice of the end windows by continuity alone needs more care. The statement is not affected |
| (37.2) [ph:clock] (TeX 16293, 16343) | the letter B (= 100) is also used for the matrix S − I |
| §37.4 [sec:Q] (TeX 16688) | the bound \|f_j\| ≤ 2L_c + 3 is replaced by \|f_j\| ≤ \|j\|, which follows at once from the recursion |
| §38.2.1 (TeX 17264) | the path estimate of §37.5 is applied with an exponent C₀′ ≥ C₀, as is said later in the section |
| §39.1.1 (TeX 17607) | the bound for the derivatives of the root function comes from the bound of the inverse (TeX 17278), not from (38.19) [eq:AC1] |
| (41.3) [eq:SH5] (TeX 19079) | the reason for E_j\|U\|² ≤ 2ϖ is that the phase density is at most twice Haar; the bound \|μ_j\| ≤ C alone gives a larger constant |
| §48.4 [win:large] (TeX 23424, 23434) | dividing by 𝒩 costs M/c_a, and the constant in the exponential is c_a²/8; the letters C_a and c_a of (48.2) [win:den] are reused in the text for these |

In §46.1.5 [step:SD3] the Lean proof has the rate 4ε for one pass, and e^{8εs_*} for two, where the paper has 2ε and e^{4εs_*}. Both are correct; only εs_* = o(1) is used.

### 3.7 The corrections relative to version 2 on Hexagon

Version 2 of hexagon:2612.01988 does not contain these 26 corrections. The first is the only one that changes a statement of the main results in §2; Theorem 1 [thm:bulk] is unchanged. The others concern proofs, constants and wording inside the paper. Some of them are also in Section 3.6, which describes what the Lean proof does.

| place | correction |
|---|---|
| (2.8) [eq:joint] | on periodic squares all three estimates are stated for l ≥ e^{BM}, not only the last one; without the condition the density bound fails on small tori |
| §2, fixed intervals crossing zero | the choice of the two end windows of the cover is specified, so that the windows between them lie in J also for a > 1 |
| (6.21) [eq-A16-16-626], proof | the sides of the boxes are rounded to integers at least one |
| (8.17) [eq-B8-8-335], proof | the column bound has the exponent max(a−2, 0) of R_* in place of a−1, which the convolution needs |
| (13.27) [cl:mixture] | the supremum is taken up to the common stop σ |
| (13.28) [cl:typical] | the two suprema are taken up to the common stop σ |
| (13.36) [cl:compact] | the constant of z_b gets its own name, since C_* is already fixed in (13.33) |
| §13.9, scalar field | the martingale primitives are those of the field ν, with noise yu |
| §13.9, coefficient calculation | the list of inputs also names (13.8) [cl:mixed] and 𝒫1 = 1 |
| (14.5) [wa:power] | the constant is 2C₀ + 1 in place of C₀, here and in the two places that quote it |
| Proposition 8 [wa:prop], proof | "for s ≥ 30Λ" in place of "since 30Λ" |
| Definition 11 [pa:lists] | the interval has between H/3 and H consecutive integers, in place of "length between H/3 and H" |
| §19.1 [ts:free], the root | uniqueness of the positive root comes from the proof of Lemma 2 [fr:root], not from §§5.1.2–5.1.3 |
| §19.1 [ts:free], spatial gap | the conclusion a₀(ξ) ≳ 1 for \|ξ\| ≥ M^{−3/4} is written out |
| Proposition 22 [prop:good], proof | the factor 4 in 4C_k Z r_*^{1−2k} (this section is not formalized) |
| (37.2) [ph:clock] | s_* = 10⁵(T + log(10V)) is written without the letter B, which denotes S − I in the same section |
| §37.4.3 [step:Q3] | \|f_j\| ≤ \|j\| ≤ 2L_c + 3 is stated for \|j\| ≤ 2L_c + 3 only |
| §38.2.1 [step:AC1] | the exponent C₀ of §37.5.1 [step:W1] is taken larger than the one obtained here |
| §39.1.1 [step:Law3] | the derivative bound uses the inverse bound before (38.19) [eq:AC1], not (38.19) itself |
| (39.12) [eq:SS5] | the energy range \|E\| ≤ 4 is stated |
| (40.12) [ct:joint], proof | hV_* ≥ 1 on the stopped interval is recalled |
| (40.13) [ct:moment], proof | the weighted Hilbert bound for C after (40.8) [ct:full] is cited |
| (41.3) [eq:SH5], proof | the factor 2 comes from the phase density and the Haar mean 1/ϖ of \|γ\|² |
| §48.3 [win:small] | the constant is 2C_k^{1/2} in place of C_k |
| §48.4 [win:large], cost of dividing by 𝒩 | M/c_a in place of C_a M |
| §48.4 [win:large], exponent | c c_a² in place of c_a |

## 4. Other routes

### 4.1 Results without a Lean statement

| result | what the library does instead |
|---|---|
| Theorem 21 [thm:preparation], (35.1) [eq:range], (35.2) [eq:time], (35.3) [eq:terminal] | nothing. This is the preparation of the state on a prescribed smaller square, at regular energies. No later section needs it for Theorem 1 [thm:bulk], and it is not formalized |
| Proposition 22 [prop:good], (35.4) [eq:good], (35.5) [pr:time] | nothing, for the same reason. The computation after (35.6) [pr:row], which §48.3 cites, is formalized for any square: `restriction_row_bound` on a torus and `planeAtom_row_bound` on the plane |
| the torus half of (3.2) [sp:density] | the torus densities are defined by the number of states divided by l². This is one side of the identity, and the other side is not needed |
| (41.18) [eq:SB13] | the case of (37.6) [eq:SC6] without truncation, in `angular_moments` |

The remaining formulas with a dash in Section 2.2 are steps inside a proof or, for (43.9) [eq:FC9], read off another formula; the table names the theorem. The longest groups are (38.9) [eq:I9]–(38.15) [eq:I15], the estimates behind `test_weight_bound` and `restore_shift`; (41.12) [eq:SB7]–(41.15) [eq:SB10], behind `weighted_transfer`; and (45.5) [eq:FA3]–(45.7) [ph:excess], behind `pad_bound`. Others are (37.15) [eq:Q3], (45.31) [eq:FA8] and (46.5) [eq:KC9]. Where a row says that a middle term is not stated, the library has only the last bound of the chain.

### 4.2 Proofs that do not follow the paper

| place | paper | Lean |
|---|---|---|
| §3 [sec:spectral], spectral averaging | sites are removed | the potential at the site is set to 0 and the rank-one formula is used, which keeps one Hilbert space |
| §3 [sec:spectral], pure point spectrum | time averages of the evolution | differentiation of measures: μ_xx is bounded by the square of a finite measure, which forces atoms (`purePoint_measure_eq_tsum_singleton`) |
| §3 [sec:spectral], limit of tori | strong resolvent convergence | compactness and uniqueness of the square-summable resolvent columns (`coupling_tendsto_sum`) |
| §3 [sec:spectral], plane counts | measurability is not discussed | the set of anchored eigenpairs is a countable union of compact sets, and so is its projection (`isFsigma_anchoredGraph`, `measurable_encard_section`) |
| (37.7) [eq:SC9], drift of the energy | a differential inequality along the clocks | the same inequality for the exact mixture over the set of closed copies at each time (`clockMix`, `energy_drift`) |
| (38.22) [eq:AC4] | the set where the denominator is small is a union of polynomially many intervals | the integral of the trace of the imaginary part is bounded by the total change of the phase, without counting intervals (`small_response`) |
| (38.23) [eq:AC5] | a quarter of the mass of the bumps is kept at each step of the path | a union bound over the steps of the path (`lower_transmission_fixed`) |
| (39.2) [eq:SV9], (39.4) [eq:jointdensity] | Taylor expansion in the shifts | symmetric second differences, with the root of the calibration moving along the shift (`branch_smooth`, `density_bounds`) |
| §40.3–§40.7 | continuous Brownian evolution and Itô's formula | Gaussian increments on a grid; maxima are controlled by an exponential supermartingale (`grid_maximal`) and by integrating in time first (`fubini_markov`) |
| (40.6) [ct:ward], existence of the root | a continuous map of a compact convex set has a fixed point | iteration of the map, which contracts the ratio \|ν − ν′\|/(Im ν Im ν′)^{1/2} uniformly (`ctRoot_exists_unique`) |
| §40.4 (TeX 18458), extension to complex parameters | subharmonicity of the logarithms of norms | logarithms truncated from below, with the mean value inequality at one point of the half-plane (`halfPlane_jensen`) |
| §40.5 (TeX 18862), comparison with the exposed law | a coupling; S_g is compared with S_0, and S_0 with S_a by (37.9) [ph:average] | a bound in total variation for bounded functions of one sample, and a direct comparison of S_g with S_a (`ct_tv_integral`, `ct_aux_compare`) |
| §41 [ph:sec]–§45 [sec:iteration], evolution of the copies | a process in continuous time, with stopping times | coin flips on a grid of times; stopping times take values in the grid (`sphere_grid_split`, `score_aperture`) |
| (41.28) [eq:SB22] | Cauchy–Schwarz over the pairs | the inequality of arithmetic and geometric means, term by term (`mixed_terms`) |
| (41.21) [eq:SB16], choice of the angles | a fixed set of shifts | the arc R/2 ≤ \|θ\| ≤ 2R, with the density bound of the shift (`strong_link`) |
| §43.1.4 [step:FC4], removal of the smoothing | a Markov bound for the smoothing density | an auxiliary weight that bounds the change of the kernel under a shift (`apertureRows_hw`) |
| (45.23) [eq:FL14] | Itô's formula for the moving kernel | summation over the nodes, with the kernel frozen between two nodes (`moving_energy`) |
| §46.1.1 (TeX 22540), completion at the end of a pass | all remaining shifts of the set are compared at once with full Cauchy shifts | the comparison is made for one block of copies at a time (`mask_energy`) |
| (46.8) [ph:copies] | Cauchy–Schwarz and Jensen | truncation and the inequality of arithmetic and geometric means (`two_copies`) |
| §48.4 [win:large], lower tail of the count | the bounded differences inequality and interlacing are quoted | same argument; both facts are proved in the library: `mcdiarmid_lower`, `interlace_card_Icc` |
| (48.9) [win:largemass] on the plane | weights over the translates | the anchor gives \|ψ(y)\| ≤ \|ψ(0)\| at once (`planeLarge_lintegral_le`) |
| §2 [sec:intro], fixed intervals | continuity of the end points of the windows | the function h is Lipschitz, with the constant written out (`fixedInterval_of_bulk`) |

Everything else in the range follows the proof of the paper, with the changes of form of Section 3.5.

# Part II. The flow, the free matrix, the polynomial square and the common correction

This part covers §§4–16 of the paper: the flow and the response of the implicit field (§§4–5), the spatial comparison (§6), the probe argument (§7), the warm estimates (§8), the continuation theorem and the returns (§§9–10), the units of the central range (§11), the free matrix (§12), and the polynomial square with the common correction (§§13–16).

## How the statements of §§4–16 are written in Lean

These conventions apply to almost every row below. They are stated once here and are not repeated.

1. **A time grid replaces continuous time.** The evolution (4.1) [eq:native] is realized by independent Gaussian draws at the nodes of a finite grid (`GridNodes`, `GridSpace`, `gridMeasure`). A statement "for all s, with high probability" becomes a statement at every node, for every grid whose mesh is at most a fixed negative power of the number of sites (`GridNodes.MeshCond`). Refining the grid does not change the law of the endpoint. Each step truncates the draw to a box of polynomial size, and a process that has left its admissible set is frozen. Stopping times are the first nodes at which a test fails.
2. **The Itô equations are identities for coefficients.** Where the paper writes a stochastic differential, Lean states the drift (generator) and the noise coefficients of the same quantity at one frozen state. The passage to the path is a one-step Gaussian Taylor expansion together with maximal inequalities for discrete martingales.
3. **Conditioning.** "Conditional on the incoming history" becomes: for every event `A` of the past of the starting node, the bad event has probability at most ε·P(A) on `A`. Failure probabilities are written V^{−D} or 𝔪^{−D} for an arbitrary D fixed before the thresholds.
4. **Parameters.** Lean uses 𝔪 = 1/γ. In §§13–16 the base of the small powers, M in the paper, is a separate parameter 𝔟 with 0 < 𝔟 ≤ 2𝔪 and 𝔪 ≤ 𝔟^{A_b}; the case 𝔟 = M is the paper's. The number A_b is chosen before B₀ and D_*.
5. **Errors and constants.** ≲, O_*(1), o(1) are written with constants that are quantified before the size of the system, or as explicit errors with an explicit threshold. The order of the quantifiers is the order of choices in the paper unless a row below says otherwise.
6. **Norms.** An operator norm bound ‖M‖ ≤ t is written as an inequality for every vector, and "‖M₁‖ + ‖M₂‖ ≤ ξ" as two inequalities with constants t₁ + t₂ ≤ ξ. The relation M ⪯ N is the inequality of the quadratic forms.
7. **Distance.** Lean uses the periodic maximum distance on the square, the paper mostly the graph distance. They differ by a factor of at most 2, so the moments J_j differ by at most 4^j.
8. **Base matrix.** The results of §§5 and 7 exist in two forms. The first is for the adjacency plus a real diagonal; the second, usually with a prime in the name, is for H₀ + diag Z with an arbitrary real symmetric H₀ that may depend on the past. The second form is needed after a correction has been installed, and §§9 and 10 use only it. A prime in other sections has no such meaning.
9. **The solution of the diagonal equation (4.2) [eq:field]** is a hypothesis of the deterministic estimates (`IsPositiveRoot`). Existence along the evolution is a conclusion of the theorems on the path (`flow_continuation'`, `cl_out'`, `prop_stage`).

In the tables, the names are given without their namespaces, and the files are relative to `Anderson2D/`. The column "relation" uses these words:
- *same*: the statement of the paper, up to the conventions above;
- *equivalent*: a different but equivalent form, or explicit constants that give the paper's form at once;
- *stronger*: fewer hypotheses, a larger range or a better error;
- *weaker*: an extra hypothesis or a smaller conclusion; the reason why it suffices is in the row or in the section on differences;
- *split*: the parts are separate theorems;
- *definition*: the formula only introduces notation.

## The numbered results of §§4–16

§§4–10 contain no numbered theorem, proposition or lemma; their results are displayed formulas and the claims of the text. They are listed by section further below.

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| Lemma 2 [fr:root], (12.1) [fr:exp] | the free root: existence, uniqueness, asymptotics | `freeRoot_central`, `freeRoot_unique` | `Free/Central.lean`, `Free/Root.lean` | stronger: every window \|E\| ≤ 𝔪^{−a} with a > 0; no parity and no upper bound for the side; uniqueness for every side, energy and γ > 0 |
| Lemma 3 [fr:gap], (12.2) [fr:freq] | the free multiplier gaps and the second moment of the shortest lift | `freeGap`, `rg_freeGap`, `freeGap_moment` | `Free/GapLower.lean`, `Free/GapCentral.lean`, `Free/Gap.lean` | stronger: no upper bound for the side; `rg_freeGap` allows every a_E > 0 |
| Lemma 4 [fr:kernel], (12.3) [fr:point] | pointwise bound of the free kernel | `freeKernel_point`, `freeKernel_le_kernelProfile` | `Free/Kernel.lean` | stronger range |
| Lemma 4 [fr:kernel], (12.4) [fr:mom] | Ward identity and moments | `freeKernel_ward`, `freeKernel_moments`, `freeKernel_moments_le` | `Fourier/Torus.lean`, `Free/Moments.lean` | stronger range |
| Lemma 5 [fr:conv], (12.6) [fr:profile], (12.7) [fr:squared] | the column profile and its convolutions | `colProfile_le`, `convProfile_bounds`, `lowSet_card_le`, `colProfile_conv`, `colProfile_conv_le` | `Free/Profile.lean`, `Free/Moments.lean`, `Free/Conv.lean` | split; stronger range |
| Lemma 6 [fr:real], (12.8) [fr:pert] | the free kernel with a real diagonal displacement | `realKernel_bound`, `realKernel_map`, `realKernel_eq_inv` | `Free/Real.lean`, `Free/RealMap.lean` | split; stronger range |
| Lemma 6 [fr:real], (12.9) [fr:map] | mapping bounds of the free kernel | `freeKernel_map` | `Free/Hls.lean` | stronger range |
| Lemma 6 [fr:real], proof | the double weight and the block bound of the free kernel | `freeKernel_map_double`, `freeKernel_map_block` | `Free/Double.lean`, `Free/Block.lean` | same; stronger range |
| Proposition 7 [cl:out] | the first proposal up to a small power | `cl_out'` | `Evol/Prop7Final.lean` | equivalent in grid form; the free solution and the free gap for all sizes between 𝔪^{1/3} and 𝔪 (`FreeGapRange`) are hypotheses, supplied by Lemmas 2 and 3; see the differences |
| Proposition 8 [wa:prop] | one stage of the polynomial square | `prop_stage` | `Stage/PropClosed.lean` | equivalent in grid form for sides at least 𝔪^{32}; see the differences; the statement is the definition `StageProp''` |
| Proposition 9 [co:jump], (15.1) [co:metric], (15.2) [co:rank] | the decomposition of the common correction, its rank and trace | `commonJumpSplit_of`, `split`, `rank_le`, `trace_le`, `install_norm_le`, `compress_lower` | `Return/CommonJumpCut.lean`, `Return/CommonJumpRank.lean`, `Return/CompressedPowers.lean` | split; the first two hold for every positive definite metric; the norm in (15.2) [co:rank] is `install_norm_le` with `compress_lower`; `rank_le` and `trace_le` take the bound for the diagonal of Z² as a hypothesis, which (15.7) [co:diag] gives |
| Proposition 9 [co:jump], (15.3) [co:active]–(15.5) [co:weighted] | the state after the correction | `jump_rest'` | `Return/JumpRest.lean` | weaker: no statement about a continuous branch; see the differences |
| Lemma 10 [co:source], (15.18) [co:sourceout] | a source space that avoids the correction | `source`, `source_normalize`, `source_pair` | `Return/SourceSpace.lean`, `Source/PairJoin.lean` | stronger: general threshold and general size of the correction |
| Definition 11 [pa:lists] | lists, rays and forward steps | `IsListFrom`, `IsCharacteristicList`, `RayType`, `ForwardStep`, `listSites` | `Return/Lists.lean` | same; the length of an interval is its number of sites |
| Proposition 12 [pa:prop] | the source estimate along all stages | `prop_pa` | `Source/Prop12.lean` | equivalent in grid form for sides at least 𝔪^{32}; see the differences; the statement is the definition `PropPa` |

## Displayed formulas of §§4–5: the field and its response

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (4.1) [eq:native] | the native Gaussian evolution | `GridNodes`, `gridMeasure` | `Grid/Space.lean` | definition; replaced by the grid of convention 1 |
| (4.2) [eq:field] | the diagonal equation and its uniqueness | `positiveRoot_unique`, `prop_asm_root_unique` | `Flow/Root.lean`, `Stage/PropAssemblyPath.lean` | uniqueness with an analytic gap, and for a Hermitian matrix without any gap |
| (4.3) [eq:form] | \|C_xz\|² = 𝔪 c_x P_xz | `field_entry_sq` | `Flow/Field.lean` | the entry identity only; the comparison of the form with grid differences is (6.5) [eq-A16-16-589] |
| (5.5) [eq-A3-3-30] | the energy identity of the free multiplier | `one_sub_multiplier`, `sum_freeKernel_sq_phase`, `sum_freeKernel_normSq_phase` | `Fourier/Multiplier.lean` | same, with the two transforms as separate identities |
| (5.11) [eq-A4-4-68] | the Markov kernel | `resp_markov` | `Flow/Response.lean` | same |
| (5.12) [eq-A4-4-70] | the response of the field | `rootField_response`, `rootField_response'`, `branch_response` | `Flow/Generator.lean`, `Flow/BaseGenerator.lean`, `Evol/Response.lean` | same as coefficients; `branch_response` assumes no gap, only that 1 − 𝒬 is invertible |
| (5.13) [eq-A4-4-71] | the response of log y, c and C | `logY_response`, `logY_response'`, `C_response`, `C_response'` | `Flow/Generator.lean`, `Flow/BaseGenerator.lean` | same as coefficients |
| (5.14) [eq-A4-4-72] | the covariance of the diagonal noise | `resp_white` | `Flow/White.lean` | same |
| (5.15) [eq-A4-4-73], (5.16) [eq-A4-4-76] | the drift insertions | `resp_drift` | `Flow/White.lean` | same, with the constant (2 + q)/(1 − q)² |
| (5.17) [eq-A4-4-79] | smoothing of the insertion | `resp_smoothing` | `Flow/White.lean` | stronger: no gap is needed |
| (5.18) [eq-A4-4-80] | the local drift | `resp_localDrift` | `Flow/LocalDrift.lean` | equivalent; the global half as a sum of two bounds |
| (5.20) [eq-A4-4-89] | rows of the frozen noise | `resp_noiseRows` | `Flow/NoiseRows.lean` | same, for rows; columns follow by symmetry and are not stated |
| (5.21) [eq-A4-4-90] | the tested noise row | `resp_noiseTest` | `Flow/NoiseRows.lean` | same for the outer bound; the middle member of the display is not stated |
| (5.22) [eq-A4-4-91] | the equation of the spatial operator | `resp_spatialEq` | `Flow/Spatial.lean` | equivalent; one coefficient identity for each pair of sites |
| (5.23) [eq-A4-4-92] | the bracket rates | `resp_bracketRates` | `Flow/Spatial.lean` | same; the constant depends only on the gap |
| (5.26) [eq-A4-4-99] | two smooth tests | `resp_smoothTests`, `resp_smoothTests'` | `Flow/SmoothTests.lean`, `Flow/BaseSpatial.lean` | same for real tests; a complex test is a combination of real ones |
| (5.33) [eq-A5-5-123] | the drift in sup norm | `resp_supNorm` | `Flow/LocalDrift.lean` | same |
| (5.34) [eq-A5-5-127] | the mass field along the path | `resp_massMaximal`, `resp_massMaximal'` | `Flow/MassMaximal.lean`, `Flow/BaseMassMaximal.lean` | the line for log y, in grid form, for all pairs of nodes; the line for c follows from c = h·y²; the bounds for the derivatives of the field are hypotheses |
| (5.35) [eq-A5-5-129] | the analytic gap along the path | `resp_gapMaximal`, `resp_gapMaximal'`, `resp_gapMaximal''` | `Flow/GapMaximal.lean`, `Flow/BaseGapMaximal.lean`, `Flow/BaseGapMaximalResp.lean` | grid form; the third fixes the constants before the initial bound; the bounds for the derivatives of the field are hypotheses |
| (5.36) [eq-A5-5-143] | the square mean of the drift | `resp_squareDrift` | `Flow/LocalDrift.lean` | same |

## Displayed formulas of §6: the spatial comparison

The theorems for (6.4) [eq-A16-16-588]–(6.7) [eq-A16-16-591], (6.10) [eq-B3-3-50]–(6.13) [eq-B3-3-55] and (6.17) [eq-B3-3-42]–(6.21) [eq-A16-16-626] are deterministic statements about one path (a `Track`). Their hypotheses are the standing assumptions of the section (`BasicHyp`), the mass drift (6.1) [eq-B3-3-35] (`MassDrift`) and the jump hypotheses (6.2) [eq-B3-3-36] (`Returns`), all in `Spatial/Action.lean`, and, where it is used, the stopped comparison (6.14) [eq-B3-3-40] (`CompareHyp`, `Spatial/Endpoint.lean`). The first three rows of the table supply them.

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (6.1) [eq-B3-3-35] | the masses along the path | `spatial_massDrift_resp`, `spatial_massDrift_resp'`, `run_mass`, `legs_massDrift` | `Spatial/EmpiricalRun.lean`, `Flow/RunCompare.lean`, `Unif/LegTrack.lean` | the first three without a return, the last across returns |
| (6.2) [eq-B3-3-36], (6.22) [eq-B3-3-76] | the jump hypotheses at a return | `transfer_returnHyp` | `Return/AfterJump.lean` | hypothesis of §6 (`ReturnHyp`), proved in §10 |
| (6.3) [eq-A16-16-587], (6.14) [eq-B3-3-40] | the stopped comparison | `spatial_stoppedCompare`, `spatial_stoppedCompare_resp`, `legs_stoppedCompare` | `Spatial/Stopped.lean`, `Spatial/StoppedRun.lean`, `Unif/LegTrack.lean` | grid form; the first is for an abstract path that may contain returns, with the decomposition of one step (`StepDecomp`, `StepBounds`, `Spatial/Tests.lean`) as a hypothesis; the second is for one leg of the flow; the last is across returns |
| (6.4) [eq-A16-16-588], (6.15) [eq-B3-3-41] | the endpoint comparison | `spatial_endpoint` | `Spatial/Endpoint.lean` | same, as a consequence of (6.14) [eq-B3-3-40] |
| (6.5) [eq-A16-16-589], (6.17) [eq-B3-3-42] | the two forms are equivalent | `spatial_formEquiv` | `Spatial/FormEquiv.lean` | same; the half for the evolved form is (6.15) [eq-B3-3-41] |
| (6.6) [eq-A16-16-590], (6.20) [eq-B3-3-43] | the low modes | `spatial_lowMode` | `Spatial/LowMode.lean` | same |
| (6.7) [eq-A16-16-591] | the far cutoff and its weighted corollary | `spatial_farCutoff`, `spatial_weightedSmall`, `spatial_compact_resp` | `Spatial/FarCut.lean` | same |
| (6.8) [eq-B3-3-45] | one jump on the form | `spatial_jumpForm` | `Spatial/Action.lean` | same |
| (6.9) [eq-B3-3-48] | one jump on the norm | `spatial_jumpDist` | `Spatial/Action.lean` | stronger: explicit constant and the reverse inequality |
| (6.10) [eq-B3-3-50] | interpolation on epochs | `spatial_epochInterp` | `Spatial/ActionEpoch.lean` | same; two premises are not used |
| (6.11) [eq-B3-3-51] | oscillation on epochs | `spatial_epochOsc` | `Spatial/ActionEpoch.lean` | same; one premise is not used |
| (6.12) [eq-B3-3-53] | the action bound | `spatial_actionBound` | `Spatial/ActionEpoch.lean` | same |
| (6.13) [eq-B3-3-55] | propagation of a field | `spatial_propagate`, `spatial_massTransport` | `Spatial/Action.lean` | same; the source at a return is written out |
| (6.18) [eq-B3-3-67] | compactness at large times | `compact_long`, `lowMode_case_long` | `Spatial/Compact.lean`, `Spatial/LowMode.lean` | same, as a step: the residual bound at the base node, the bound for the sources at returns and the norm comparisons are hypotheses, supplied in `lowMode_case_long` |
| (6.19) [eq-B3-3-71] | compactness at short times | `compact_bchain`, `lowMode_case_short`, `compact_short` | `Spatial/Compact.lean`, `Spatial/LowMode.lean` | `compact_bchain` is (6.19) [eq-B3-3-71]: same, as a step: the drift of the weights and the bounds of one jump are hypotheses, supplied in `lowMode_case_short`; `compact_short` is the bound for the norm of g that follows in §6.2.9 |
| (6.21) [eq-A16-16-626] | the shell bound | `spatial_shell`, `spatial_shell_resp`, `run_shell` | `Spatial/Shell.lean`, `Flow/RunSpatial.lean` | stronger: also m = 0; box sides are at least one |
| (6.23) [eq-B3-3-77], line 1 | the empirical line | `spatial_empiricalLine`, `spatial_empiricalLine_resp`, `legs_empLine`, `masses_returns'` | `Spatial/Empirical.lean`, `Spatial/EmpiricalLineRun.lean`, `Unif/Returns.lean` | `masses_returns'` is the full line, with the initial error and the sum over the returns; its initial bound is pointwise, and the bounds for the jumps are hypotheses on past events; the first two bound the increment of the field on one leg (the first for an abstract process), the third the field minus its jumps across returns |
| (6.23) [eq-B3-3-77], line 2 | the gap line | `spatial_gapLine`, `spatial_gapLine_resp`, `legs_gapLine` | `Spatial/Empirical.lean`, `Spatial/EmpiricalRun.lean`, `Unif/LegTrack.lean` | the first for an abstract process that may jump at returns; the second on one leg of the flow; the last across returns |

## Displayed formulas of §7: the probe

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (7.1) [eq-A8-8-255], (7.2) [eq-A8-8-256] | the matrix bounds | `highClosure_etaBound'`, `highImprove_matrixBounds` | `Flow/HighClosure.lean`, `Flow/HighImprove.lean` | definitions `EtaBound`, `MatrixBounds` (`SiteTest/Weights.lean`); the first theorem gives the second bound of (7.1) [eq-A8-8-255] from the shell bound and the far cutoff, the second the other bounds from the local tests and the global norm |
| (7.3) [eq:probe-ratios] | the two scalar tests before the first hit | `closure_beforeHit` | `SiteTest/Closure.lean` | the tests are the definitions `Y0Fun`, `YmFun`; the theorem bounds the weighted 4,c norms of the output before the first hit |
| (7.4) [eq-A17-17-647] | the crossing bound | `probe_crossing`, `probe_crossing'`, `probe_crossing''` | `SiteTest/Crossing.lean` | grid form, with the start 1/8 and the level 1 of the paper (`GoodStart`, `Hit`), the hypothesis γA^{2(2+d)} ≤ γ₀, and the extra failure 24e^{−N/2}, N the grid parameter |
| (7.5) [eq-A8-8-262]–(7.8) [eq-A8-8-267] | feedback of the output | `probe_feedback` | `SiteTest/Feedback.lean` | same for the variance of υ in (7.5) [eq-A8-8-262], for (7.6) [eq-A8-8-264] and (7.7) [eq-A8-8-265], and for the first bound of (7.8) [eq-A8-8-267]; the equations of (7.5) [eq-A8-8-262] are the response (5.12) [eq-A4-4-70], (5.13) [eq-A4-4-71]; the later bounds of (7.8) [eq-A8-8-267] by H·R² are not stated |
| (7.9) [eq-A8-8-278] | cells and weights | `probe_cellPacking` | `SiteTest/Weights.lean` | for comparable product grids only, which is the case used |
| (7.10) [eq-A8-8-279], (7.11) [eq-A8-8-281], (7.13) [eq-A8-8-289] | the weighted output | `probe_weightedOutput` | `SiteTest/Feedback.lean` | (7.11) [eq-A8-8-281] and (7.13) [eq-A8-8-289], with explicit powers of the amplitude; (7.10) [eq-A8-8-279] is a step of the proof and is not stated |
| (7.12) [eq:probe-split] | near and far split | `probe_split` | `SiteTest/Weights.lean` | same, as an inequality between numbers; the premise, t_x at most αd_mρ + t_I + C₀, is a hypothesis, as in the text around the formula |
| (7.14) [eq-A8-8-276] | the injection | `probe_injection`, `probe_injection'` | `SiteTest/Scalar.lean`, `SiteTest/ScalarBase.lean` | stronger: error C_*(A^{2+d}√γ + A^{2(2+d)}γ) |
| (7.15) [eq-A8-8-290] | the bracket | `probe_bracket`, `probe_bracket'` | `SiteTest/Scalar.lean`, `SiteTest/ScalarBase.lean` | same |
| (7.16) [eq-A9-9-315] | the closure of the scalar tests | `probe_closureY0`, `closure_driftY0'` | `SiteTest/Scalar.lean`, `SiteTest/Closure.lean` | equivalent, with an explicit margin |
| (7.17) [eq-A17-17-635] | the local tests | `highImprove_localTests` | `Flow/HighImprove.lean` | `LocalTests` is a definition; the theorem supplies it |
| (7.18) [eq-A9-9-311] | the masses in a window | `run_window` | `Flow/RunCompare.lean` | same for log y, for every D₁ > 0; A(a) ≤ 2A(s) is a condition on the schedule, which `AWeight_doubling` gives for the weights of §9 |
| (7.19) [eq-A9-9-317], (7.24) [eq-A9-9-332] | detection by the probe | `probe_detect`, `detect_probeZ_eq` | `SiteTest/Detect.lean` | (7.19) [eq-A9-9-317] is the definition `probeXi` (`SiteTest/Entropy.lean`); `probe_detect` is equivalent to (7.24) [eq-A9-9-332] |
| (7.20) [eq-A9-9-320] | the entropy of the probe law | `probe_entropy`, `entropy_twoSet` | `SiteTest/Entropy.lean` | same, with the bound for c(B) as a hypothesis |
| (7.25) [eq-A17-17-649] | the improved local tests | `probe_improve`, `probe_improve'`, `probe_improve''` | `SiteTest/Improve.lean`, `SiteTest/ImproveStop.lean` | grid form; (7.25) [eq-A17-17-649] is the condition on k and a hypothesis; the conclusion is the local tests with half the bound |
| §7.2.5 | global smoothing from local tests | `probe_globalSmoothing`, `globalSmoothing_ward` | `SiteTest/GlobalSmoothing.lean` | same conclusion with explicit constants |

## Displayed formulas of §8: the warm estimates

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (8.1) [eq-A11-11-420], (8.2) [eq-A11-11-421] | weighted inverse and smoothing | `warm_inverse` | `Warm/Inverse.lean` | the bounds that go with (8.1) [eq-A11-11-420], and (8.2) [eq-A11-11-421]; the equations in (8.1) [eq-A11-11-420] are `branch_response`; weaker: the weighted bound for 1 ≤ p < ∞ and real directions, which are the cases used |
| (8.4) [eq-A11-11-429] | the fourth moment of a column | `warm_column`, `base_column` | `Warm/Column.lean`, `Stage/BaseColumn.lean` | equivalent, with explicit errors |
| (8.5) [eq-B7-7-302] | displacement moments | `warm_displacement` | `Warm/Displace.lean` | equivalent |
| (8.6) [eq-A11-11-422] | the spatial equation | `warm_spatialEq` | `Warm/Displace.lean` | same |
| (8.7) [eq-B7-7-298] | mass of long transitions | `warm_longTransitions` | `Warm/Displace.lean` | equivalent |
| (8.8) [eq-B9-9-350] | the wide resolvent | `warm_wideEq` | `Warm/Wide.lean` | same |
| (8.9) [eq-B9-9-351] | its bounds | `warm_wideBounds`, `warm_wideFixed` | `Warm/Wide.lean` | weaker: the first assumes J₀ ≤ 𝔪, which holds along the flow; the second is the form with a fixed absorption |
| (8.10) [eq-B9-9-354] | the width at the end | `warm_wideDiscrete` | `Warm/WideDiscrete.lean` | grid form, with the extra error e^{δ/2}√F₀·mesh; a deterministic step: the bound for the logarithm at every node is a hypothesis |
| (8.11) [eq-B9-9-357] | the freezing identities | `warm_freezeIdentities` | `Warm/Wide.lean` | same |
| (8.12) [eq-B8-8-328] | the equation of the dilation and the covariance of the noise block | `conjActiveDil_response`, `conjPassiveDil_dil`, `warm_noiseCov` | `Stage/ConjActiveDil.lean`, `Stage/ConjPassiveDil.lean`, `Warm/Diagonal.lean` | the equation, as coefficients, is stated for the two matrices of §14.6–14.7 and is a hypothesis of `warm_barrier`; `warm_noiseCov` is the covariance bound that follows (8.12) [eq-B8-8-328], for the real and the imaginary part |
| (8.13) [eq-B8-8-329] | the matrix barrier | `warm_barrier` | `Warm/Barrier.lean` | grid form; as in the paper, the equation (8.12) [eq-B8-8-328] and the bounds for the covariance and the columns (`PairNoise`, `PairCols`) are hypotheses; bounds for the derivatives are added |
| (8.14) [eq-B8-8-330], (8.15) [eq-B8-8-331] | the initial scalar bounds | `warm_extract` | `Warm/Diagonal.lean` | same; (8.14) [eq-B8-8-330] is the hypothesis and (8.15) [eq-B8-8-331] the conclusion |
| (8.16) [eq-B8-8-332] | the diagonal drift | `warm_diagDrift` | `Warm/Diagonal.lean` | same |
| (8.17) [eq-B8-8-335] | the diagonal noise | `warm_diagNoise` | `Warm/Diagonal.lean` | same bound; the proof separates the two end terms |
| (8.18) [eq-B11-11-417]–(8.20) [eq-B11-11-447] | three lines | `warm_widthRatio`, `warm_columnGain`, `warm_movingWeight`, `threeLines_conj` | `Warm/ThreeLines.lean` | split: (8.18) [eq-B11-11-417] is `warm_widthRatio`, (8.19) [eq-B11-11-420] is `warm_columnGain`, (8.20) [eq-B11-11-447] is `warm_movingWeight` |
| (8.21) [eq-A12-12-487] | Gaussian concentration | `gauss_conc`, `gauss_conc_cond` | `Grid/GaussConc.lean` | same constant, for every Lipschitz bound, and given the past |

## Displayed formulas of §9: continuation, sources and the legs

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (9.1) [eq-A17-17-631] | the form comparison on the run | `run_form` | `Flow/RunSpatial.lean` | the display is the definition `CellGrid.form` (`Spatial/CellGrid.lean`); the theorem compares the form with it at every node |
| (9.2) [eq-A17-17-632] | the empirical bound | `run_emp` | `Flow/RunCompare.lean` | the display is the definition `EmpErr` (`Flow/Entrance.lean`); the theorem gives it at every node with the final accuracy |
| (9.3) [eq-A17-17-633] | the weighted cell bounds | `highImprove_cells` | `Flow/HighImprove.lean` | `CellWeighted` is a definition; the theorem supplies it |
| (9.4) [eq-A17-17-634] | the field envelope | `flow_fieldEnvelope` | `Flow/FieldEnvelope.lean` | same; the bounds for the derivatives of the field are hypotheses |
| (9.5) [eq-B19-19-706], (9.11) [eq-B19-19-712] | the low moments | `flow_lowMoments`, `flow_lowMoments'` | `Flow/LowMoments.lean` | (9.5) [eq-B19-19-706] is the definition `ceilH` (`Flow/Entrance.lean`); (9.11) [eq-B19-19-712] is the same, with failure V^{−D}; the compactness (9.7) [eq-A17-17-641], the shell bound (6.21) [eq-A16-16-626] and the matrix bounds before the stop are hypotheses; the primed form needs the compactness for a finite list of accuracies only |
| (9.6) [eq-B19-19-708] | the high bounds at the entrance | `highImprove_start` | `Flow/HighImprove.lean` | one order k and a constant amplitude; see the differences |
| (9.7) [eq-A17-17-641] | compactness | `flow_compactInit`, `run_compact`, `spatial_compact_resp` | `Flow/Compactness.lean`, `Flow/RunSpatial.lean`, `Spatial/FarCut.lean` | equivalent: for a finite list of accuracies fixed before the run |
| (9.8) [eq-A17-17-642] | the drift of a row | `flow_rowDrift`, `flow_rowDrift'` | `Flow/RowDrift.lean` | same as coefficients |
| (9.9) [eq-A17-17-643], (9.10) [eq-A17-17-644] | the weighted kernel and the mixed term | `flow_weightedKernel`, `flow_mixedTerm` | `Flow/Compactness.lean` | the first is (9.9) [eq-A17-17-643]; the second states the bound 4K + K/12 for the whole pairing; (9.10) [eq-A17-17-644], the bound K/12 for the mixed term, is the step that gives it |
| §9.1.2, the continuation theorem [flow:continue] | the continuation theorem | `flow_continuation'` | `Flow/Continuation9.lean` | equivalent in grid form, when the last node of the whole grid is at most p = 1 + log V |
| (9.12) [eq-A17-17-651] | sources on small spaces | `flow_sources`, `restart_sources` | `Flow/Sources.lean`, `Unif/RestartSources.lean` | same; the second restarts at a later node and is for the space spanned by the range of one matrix (a correction) and one site |
| (9.13) [eq-A17-17-652] | pairs of sites | `flow_sitePairs`, `flow_sitePairsLoc`, `restart_sitePairs` | `Flow/SitePairsPaper.lean`, `Flow/SitePairs.lean`, `Unif/RestartSitePairs.lean` | same, with the standing assumptions written out |
| (9.14) [eq-A17-17-657]–(9.16) [eq-A17-17-660] | the drift of the source quotients | `flow_Ndrift`, `flow_Fdrift`, `flow_Adrift` | `Flow/SourceDrift.lean` | same as coefficients |
| §9.1.8 | commutators on moving spaces | `comm_opBound`, `comm_driftBound` | `Flow/CommOps.lean` | same, for all orders with r, b + 3 ≤ k |
| (9.18) [eq-B19-19-704] | the decreasing weights | `dWeight_logDeriv` | `Unif/LegWeights.lean` | the display is the definition `dWeight`; the theorem: the weight increases, at rate at most 1/100 |
| (9.19) [eq-B19-19-707] | the amplitude | `AWeight_doubling` | `Unif/LegWeights.lean` | the display is the definition `AWeight`; the theorem gives A(a) ≤ 2A(s) on a window |
| (9.20) [eq-B19-19-705] | the weights at the entrance | `weights_entrance` | `Unif/LegWeights.lean` | same, from a bound for the initial moment, which `warm_entry` gives |
| (9.21) [eq-B19-19-738], (9.22) [eq-B19-19-739] | the terminal weights and rows | `terminal_weights`, `terminal_rows` | `Unif/LegWeights.lean` | same; the lower bound for the time is a hypothesis |
| §9.2.1–§9.2.4 | recovery of all tests on one leg | `leg_recovery`, `leg_recovery'`, `leg_recovery_all` | `Unif/LegRecovery.lean`, `Inner/LegOrder.lean` | the third is for all large orders with ceilings fixed first |
| §9.1.3, §9.2.1 | comparisons at an outgoing trace | `legs_outgoingComp` | `Unif/OutgoingComp.lean` | same, with constants from the first entrance |
| §9.2.2 | the first entrance | `warm_entry` | `Unif/WarmEntry.lean` | the entrance tests of high order: the weights and the cells (`InitCells`, `SiteTest/Weights.lean`), from the entrance conditions; the hopping sums and the range are at most 𝔪^{c_K} (`HopRange`, `Return/TransferData.lean`) |

## Displayed formulas of §10: sparse corrections

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (10.1) [eq-B21-21-794] | the initial condition of the path estimate | `initP_iff_mat`, `initP_initW`, `initW_initP` | `Return/PathDet.lean` | same; both forms are proved equivalent |
| (10.3) [eq-B21-21-796]–(10.5) [eq-B21-21-798] | the path estimate on a real space | `path_est` | `Legs/PathEst.lean` | grid form (the statement is the definition `PathEstStmt`); the middle term of (10.4) [eq-B21-21-797] is not stated |
| (10.6) [eq-B21-21-802] | the scalar drift | `U_drift`, `rel_step` | `Return/PathDet.lean`, `Legs/RelStep.lean` | `U_drift` as in the paper; the step on the grid has −U/2 + H/16 |
| (10.7) [eq-B20-20-745], (10.8) [eq-B20-20-747] | the state before a return and its sources | `uniform_stepCarry` | `Unif/StepCarry.lean` | hypotheses (`PreReturn`, `SourceBoundOn`); the theorem carries them over one step |
| (10.9) [eq-B20-20-749], (10.11) [eq-B20-20-751], (10.12) [eq-B20-20-752] | the state after a return | `transfer_root`, `transfer_root'`, `after_jump` | `Return/AfterJump.lean` | same, with a trace norm charge for the rank |
| (10.10) [eq-B20-20-750] | the change of the form | `transfer_form`, `transfer_form'` | `Return/TransferForm.lean` | same |
| (10.13) [eq-B20-20-755] | the scattering matrix | `scatter_identities`, `scatter_bounds`, `charge_of_rank`, `exponent_ward` | `Return/Scatter.lean`, `Return/TransferData.lean` | same, split |
| (10.14) [eq-B20-20-758] | the cost of a product with a differentiated change | `exponent_diffChange` | `Return/TransferData.lean` | the inequality between the exponents only, that is, the last step of the display; that the cost is at most the exponential on the left is not stated; it belongs to the proof of (10.15) [eq-B20-20-761] in `Return/PatchColumn.lean`, which does its own count of the exponents |
| (10.15) [eq-B20-20-761] | patched columns | `patch_column`, `patch_column'`, `patch_column''` | `Return/PatchColumn.lean` | weaker: the 4,c norm only |
| (10.16) [eq-B20-20-762], (10.17) [eq-B20-20-763] | patched cells | `transfer_patch`, `transfer_patch'`, `transfer_patch''` | `Return/TransferCells.lean` | one orientation, for the patch of the cell of x |
| (10.18) [eq-B20-20-766]–(10.21) [eq-B20-20-769] | the root correction | `root_correct`, `root_correct'`, `rootCorrect_core`, `trn_segGap` | `Return/RootCorrect.lean`, `Trans/SegGap.lean` | (10.20) [eq-B20-20-768] is a conclusion; (10.18) [eq-B20-20-766], (10.19) [eq-B20-20-767], (10.21) [eq-B20-20-769] are steps of the proof |
| (10.22) [eq-B20-20-781] | locality of the correction | `transfer_locality` | `Return/Locality.lean` | equivalent, as quadratic forms on the vectors supported near the unreturned places |
| (10.23) [eq-B20-20-782], (10.24) [eq-B20-20-783] | no repeated loss of dimension | `keptSpace_jump` | `Return/Locality.lean` | stronger: for every ε > 0; the closeness of the two quadratic and quartic expressions is a hypothesis, supplied by `transfer_locality` |
| (10.26) [eq-B22-22-810] | the envelope after a restart | `restart_envelope'` | `Unif/Envelope.lean` | same, from any node of the past, with failure V^{−D}; `EnvLe` is the definition of the bound |
| (10.25) [eq-B20-20-784] | the estimate along all legs | `leg_keep` | `Legs/Keep.lean` | equivalent; the statement `LegKeepStmt`, which serves also (25.3) [low:A:3]; it takes the path estimate as a hypothesis, supplied by `path_est` |

## Displayed formulas of §§11–12: units and the free matrix

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (11.1) [intro:units] | the units of the central range | `conjPassiveDil_root`, `passDiagNode_baseRoot` | `Stage/ConjPassiveDil.lean`, `Stage/PassDiagNode.lean` | definitions `clData` (`Evol/Reference.lean`) and, for a general base, `baseData` (`Stage/Process.lean`); the theorems show, for a general base, that the state in these units is a positive solution |
| (11.2) [intro:schedule] | the schedule of the lists | `size_eventually` | `Return/ListCount.lean` | the consequences that are used |
| (12.5) [fr:chart] | Fourier decay near a curved level set | `chart_fourier_le`, `oscillatory_second_deriv_le` | `Free/Chart.lean`, `Free/Oscillatory.lean` | weaker: decay of order 2 only, which is what both uses need |
| §12, plane kernel | the bound (12.3) [fr:point] on ℤ² | `planeKernel_point` | `Free/KernelPlane.lean` | same |

## Displayed formulas of §13: the first proposal

Many of the theorems at one state or on the path take the free solution (`FreeRoot`, `Free/Root.lean`) and the free gap (`FreeGapHyp`, `Evol/Inverse.lean`) as hypotheses; Lemmas 2 and 3 supply them. The rows do not repeat this.

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (13.1) [cl:reference] | the reference flow | `refU_window`, `refU_window_l2`, `refQ_scalar`, `refQ_multiplier`, `low_refL_nonneg` | `Evol/ComparisonNode.lean`, `Evol/Reference.lean`, `Evol/RootShift.lean`, `Evol/LowDecay.lean` | definitions `refU`, `refL`, `refQ`, with the bounds that are used |
| (13.2) [cl:coeff] | the equations without a gap | `branch_response`, `baseBranch_coeff` | `Evol/Response.lean`, `Stage/BaseLocal.lean` | same as coefficients; the second states only the two coefficients of the field, for a general base |
| (13.3) [cl:comparison] | comparison with the reference | `cl_late`, `cl_comparison`, `cl_highRatio` | `Evol/Late.lean`, `Evol/ComparisonClaim.lean`, `Evol/HighRatio.lean` | same; `cl_late` takes the result of §13.8 (`LowRatioOut`) as a hypothesis, which `cl_lowRatio` (`Evol/LowRatio.lean`) proves |
| (13.4) [cl:envelope] | the envelope | `cl_late`, `low_envelope`, `bQty_le` | `Evol/Late.lean`, `Evol/LowDecay.lean`, `Evol/HighBarrier.lean` | same; `cl_late` takes `LowRatioOut` as a hypothesis, which `cl_lowRatio` proves |
| (13.5) [cl:smooth] | the smooth part of Q | `cl_lateSmooth` | `Evol/LateSmooth.lean` | same |
| (13.6) [cl:passive] | the passive diagonal | `cl_passive`, `passive_reduce`, `passive_power`, `passive_column`, `passive_freeDiag` | `Evol/Passive.lean`, `Evol/PassiveReduce.lean`, `Evol/PassiveTools.lean` | same, on trial grids; `cl_passive` takes `LowRatioOut` as a hypothesis, which `cl_lowRatio` proves |
| (13.7) [cl:integrals] | the claim on two integrals | `cl_comparison` | `Evol/ComparisonClaim.lean` | same |
| (13.8) [cl:mixed] | the mixed norm | `cl_mixed` | `Evol/Response.lean` | same, for a real symmetric matrix |
| (13.9) [cl:basic] | the basic bounds | `warm_inverse`, `ord_basic` | `Warm/Inverse.lean`, `Stage/Scalar.lean` | equivalent, with explicit logarithms; `warm_inverse` has the bounds for u, B₁ and v when the inverse is bounded; `ord_basic` has only those for v and 𝒱, when ‖Q‖ ≤ 1/4 |
| (13.10) [cl:row], (13.11) [cl:forms] | rows and forms | `cl_row`, `cl_forms`, `cl_row'`, `cl_forms'` | `Evol/Local.lean`, `Stage/BaseLocal.lean` | for real test functions, which are the ones used |
| (13.12) [cl:analytic] | the analytic derivative | `cl_analytic`, `cl_analytic'` | `Evol/Local.lean`, `Stage/BaseAnalyticQ.lean` | split into three bounds |
| (13.13) [cl:inverse], (13.14) [cl:primitive] | the inverse along the path | `cl_inverse`, `cl_inverse'`, `cl_latePrimitive` | `Evol/Inverse.lean`, `Stage/BaseAnalytic.lean`, `Evol/LatePrimitive.lean` | same; (13.14) [cl:primitive] is an expression: `cl_inverse` bounds its bracket and `cl_latePrimitive` the primitives |
| (13.15) [cl:inj], (13.16) [cl:symbol] | the injection on a subspace | `cl_inj`, `ord_inj`, `frame_inj` | `Evol/Inverse.lean`, `Stage/Scalar.lean`, `Stage/FrameSymbol.lean` | same, for a state close to the reference and ℓ ≤ L; the free gap is a hypothesis; (13.16) [cl:symbol] is the multiplier in the proof and is not stated |
| (13.17) [cl:fourth] | the fourth moment | `cl_fourth` | `Evol/Fourth.lean` | same at one state |
| (13.19) [cl:legs] | both legs of a column | `cl_legs` | `Evol/Columns.lean` | same; (13.18) [cl:three] is the definition `ColTests` |
| (13.20) [cl:smallfourth] | small fourth moments | `cl_smallFourth` | `Evol/ColumnsTwo.lean` | equivalent, with L⁴ ≤ Y for L = o(Y^{1/4}) |
| (13.21) [cl:physical] | the physical inverse | `cl_physical_norm`, `cl_physical_bound`, `cl_physical` | `Evol/ColumnsTwo.lean`, `Evol/Physical.lean` | split |
| (13.22) [cl:feedback] | the feedback of the drift | `cl_feedback` | `Evol/Projection.lean` | equivalent, with explicit levels |
| (13.23) [cl:projection] | the projected columns | `cl_projection`, `highProj_facts` | `Evol/Projection.lean` | equivalent, with explicit levels |
| (13.24) [cl:early] | improvement of the state tests | `typ_improve` | `Evol/TypicalImprove.lean` | the display is the definition of the stop, `earlyStop` (`Evol/TypicalStop.lean`); the theorem improves its tests other than the first three (`typImproved`) up to the stopping node |
| (13.25) [cl:translation] | averages of fourth powers | `typ_fourthAvg`, `typ_driftCol` | `Evol/TypicalAverage.lean` | same; the first at one state, under its tests |
| (13.26) [cl:average] | the averaged bound | `typ_average` | `Evol/TypicalAverage.lean` | same, for every invariant event |
| (13.27) [cl:mixture] | the mixture | `typ_mixture` | `Evol/TypicalMixture.lean` | for the stopped solution, which is the reading the proof gives |
| (13.28) [cl:typical] | one pair of sites | `typ_pair` | `Evol/TypicalPair.lean` | for the stopped solution |
| (13.29) [cl:pair] | a typical state near every state | `gauss_enlarge`, `grid_enlarge` | `Grid/Tools.lean`, `Evol/FixedTools.lean` | the display is the definition `PairTyp` (`Evol/PairShift.lean`); the theorems say that, outside a small event, every state is near a state of a set of probability at least 1/2; that the typical paths (`FixedTyp`, `Evol/Fixed.lean`) are such a set is a step in the proof of `cl_fixed` |
| (13.30) [cl:fielddiff], (13.31) [cl:local] | the difference of two states | `cl_fieldDiff`, `cl_local` | `Evol/PairShift.lean` | same at two states |
| (13.32) [cl:shift] | the shift identity | `cl_shift`, `cl_pairShift` | `Evol/ShiftIdentity.lean`, `Evol/PairShiftBound.lean` | `cl_shift` is the identity; `cl_pairShift` states the bounds that follow from it |
| (13.33) [cl:fixed] | the fixed bounds | `cl_fixed`, `fixed_induction` | `Evol/Fixed.lean`, `Evol/FixedTools.lean` | same; the bound is for each of the three maxima |
| (13.34) [cl:barriers] | three barriers | `cl_barriers`, `lowBarrier_L`, `lowBarrier_H`, `lowBarrier_U` | `Evol/LowBarrierMatrix.lean`, `Evol/LowBarrierMatrixProc.lean` | same, with 0.9 of the barriers; the bounds at time log T₀ and the tests of the comparison are part of the event |
| (13.35) [cl:decay] | decay of the envelope | `cl_decay` | `Evol/LowDecay.lean` | stronger: for every T₀ ≥ 1; a deterministic consequence of the tests (`lowTests`, `Evol/LowStop.lean`) |
| (13.36) [cl:compact] | the compact part | `cl_compactForm`, `cl_compactZ` | `Evol/LowDecay.lean` | same, with its own constant for z_b |
| (13.37) [cl:directional], (13.39) [cl:drifts] | the two rates of the barriers | `lowBarrierRates_rate`, `lowBarrierRates_drift`, `lowBarrierMatrixProc_drift` | `Evol/LowBarrierRates.lean`, `Evol/LowBarrierMatrixProc.lean` | equivalent |
| (13.38) [cl:matrixrate] | the rate of the matrix barrier | `lowBarrierMatrixProc_rate` | `Evol/LowBarrierMatrixProc.lean` | equivalent |
| (13.40) [cl:cells] | smooth kernels on cells | `cl_cells` | `Evol/Smooth.lean` | same |
| (13.41) [cl:heat] | the heat kernel | `cl_heat` | `Evol/Smooth.lean` | same, with the assumption ℓ ≤ 𝔪^A written out |

## Displayed formulas of §14: one stage

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (14.1) [wa:caps] | the caps A and B | `caps_capHyp` | `Stage/Caps.lean` | definitions `capA`, `capB`, `capLen`; the theorem gives their properties |
| (14.2) [wa:ordinary] | the ordinary conclusions | `start_ordinary`, `passDiag_holds'`, `ordScalar_split` | `Stage/StartCentral.lean`, `Stage/PassDiagCap.lean`, `Stage/Scalar.lean` | `Ordinary` (`Stage/Defs.lean`) is a definition, with an explicit error for o(1); `start_ordinary` gives it at the start, `passDiag_holds'` its passive diagonal along the stage, `ordScalar_split` splits its scalar lines; at every node it is part of `prop_stage` |
| (14.3) [wa:spatial] | the spatial conclusions | `start_spatial`, `restart_spatial_step`, `restart_holds`, `terminalCells_exp` | `Stage/StartDecay.lean`, `Stage/RestartStep.lean`, `Stage/Restart.lean`, `Stage/TerminalCells.lean` | definitions `SpatialFirst`, `SpatialLate`, `SpatialEnd` |
| (14.4) [wa:terminal] | the terminal conclusions | `terminal_holds`, `terminalCells_poly` | `Stage/Terminal.lean`, `Stage/TerminalCells.lean` | definition `TerminalEnd`; the pair tests behind it hold from time 31 log 𝔪 on |
| (14.5) [wa:power] | a power of Q is small | `wa_power`, `wa_power_frame` | `Stage/Scalar.lean` | the constant is 2C + 1; see the differences |
| (14.6) [wa:triangular] | the triangular system | `wa_triangular_coeff'`, `rowClean_duhamel`, `row_line_path` | `Stage/RowCoeff.lean`, `Stage/RowClean.lean`, `Stage/Row.lean` | split into the coefficients and the discrete Duhamel sum |
| (14.7) [wa:scalar] | the scalar lines | `wa_scalar` | `Stage/Scalar.lean` | same |
| (14.8) [wa:fixed] | the fixed shift | `fixed_ratio_iff`, `fixed_eq`, `fixed_passive`, `fixed_res_cmp`, `fixed_incoming`, `fixedShift_holds` | `Stage/FixedShiftAlg.lean`, `Stage/FixedShift.lean` | equivalent: the shifted and the passive matrix are written as resolvents of one matrix with two absorptions (`fixed_eq`, `fixed_passive`) and compared as forms (`fixed_res_cmp`); `fixedShift_holds` has the mixed bounds that result; the first identity is not stated in the displayed form |
| (14.10) [wa:displacement] | the displacement moments | `displacementDrift_coeff`, `displacement_path`, `displacementClaim_claim`, `displacement_holds` | `Stage/DisplacementDrift.lean`, `Stage/DisplacementPath.lean`, `Stage/DisplacementClaim.lean`, `Stage/Displacement.lean` | split |
| (14.11) [wa:high], (14.12) [wa:decline] | rows with an exponential weight | `rowExpPath_stage`, `rowExpHigh_drift`, `rowExp_holds` | `Stage/RowExpPath.lean`, `Stage/RowExpHigh.lean`, `Stage/RowExp.lean` | split |
| (14.13) [wa:shells] | the outer shells | `rowExpShell_state`, `rowExpShell_frame` | `Stage/RowExpShell.lean` | same |
| (14.14) [wa:trace] | active conjugation, the operator | `conjActiveDil_pairCols`, `conjActiveDil_barrier`, `conjActiveProb_path`, `conjActive_holds` | `Stage/ConjActiveDil.lean`, `Stage/ConjActiveProb.lean`, `Stage/ConjActive.lean` | split: `conjActiveDil_pairCols` is the display, which is the hypothesis of the barrier; the others bound the operator; for the passive side the two are `conjPassiveDil_cols` (`Stage/ConjPassiveDil.lean`) and `conjPassiveProb_barrier` (`Stage/ConjPassiveProb.lean`) |
| (14.15) [wa:active] | active conjugation, the columns | `conjActiveCol_core`, `conjActiveCol_state` | `Stage/ConjActiveCol.lean` | same |
| (14.16) [wa:tworates] | passive conjugation, the rates | `conjPassiveCol_rates`, `conjPassiveProb_window` | `Stage/ConjPassiveCol.lean`, `Stage/ConjPassiveProb.lean` | the first is the display; the second is the bound of the operator on a window, which it uses |
| (14.17) [wa:pass4] | passive conjugation, the columns | `conjPassiveCol_pass4`, `conjPassiveStart_four`, `conjPassive_holds` | `Stage/ConjPassiveCol.lean`, `Stage/ConjPassiveStart.lean`, `Stage/ConjPassive.lean` | split |
| (14.18) [wa:pair] | the pair test | `pairTests_holds` | `Stage/PairTests.lean` | same |
| (14.19) [wa:bounds] | the drift of the pair test | `pair_window_bounds` | `Stage/PairTestsDrift.lean` | same, over a window of nodes |
| (14.20) [wa:detect] | detection by the pair test | `pair_detect_pair`, `pair_detect_global` | `Stage/PairTestsDetect.lean` | split |
| (14.21) [wa:sum] | the sum over pairs | `Pair_Pt.pair_sum_core` | `Stage/PairTestsSum.lean` | same |

## Displayed formulas of §§15–16: the common correction and the sources

| paper | content | Lean | file | relation |
|---|---|---|---|---|
| (15.6) [co:dyad] | dyadic compression, the scalar inequality | `dyad_scalar` | `Return/CompressedPowers.lean` | same |
| (15.7) [co:diag] | the diagonal of the compressed powers | `diag_le`, `compression_le` | `Return/CompressedPowers.lean`, `Return/Compression.lean` | the bound for the diagonal, with explicit constants, and Z² ≤ the compression; the mixed norm bound of the same formula is not in these theorems |
| (15.8) [co:dom] | domination by the metric | `jump_dom` | `Return/JumpDom.lean` | same, with C·R² for M^{5κ_w}; the spatial line (`SpatialFirst`) and the geometry of the cells (`CellGeom`) are hypotheses |
| (15.9) [co:legs] | the two legs | `jump_legs` | `Return/JumpLegs.lean` | equivalent, with a free constant ρ for M^{5κ_w} |
| (15.10) [co:wood] | the inverse formula | `wood` | `Return/Continuation.lean` | stronger: for every invertible C |
| (15.11) [co:sand] | continuation in the correction | `continuation` | `Return/Continuation.lean` | the inequality, as ‖F‖ ≤ 4ρ(δ + t), is stated at the solution in the ball; the continuation is replaced by a fixed point, see the other routes |
| (15.12) [co:der] | the derivative in the correction | `jump_active23` | `Return/JumpActive.lean` | `jump_active23` states the lines of (15.3) [co:active] for Q and the kernels that result; the derivative itself is a step of its proof |
| (15.13) [co:unweighted] | unweighted columns | `jump_unweighted` | `Return/JumpUnweighted.lean` | equivalent, as three bounds |
| (15.14) [co:dyadwidth] | the dyadic width | `dyadWidth_scalar` | `Return/JumpPassive.lean` | same, for the spectral values |
| (15.4) [co:passive] | the passive side | `jump_passive` | `Return/JumpPassive.lean` | equivalent |
| (15.15) [co:block], (15.16) [co:conj] | blocks and conjugation | `jump_block`, `jump_conj` | `Return/JumpBlock.lean` | equivalent |
| (15.5) [co:weighted] | the weighted side | `jump_weighted` | `Return/JumpWeighted.lean` | equivalent, with a larger intermediate power |
| (15.17) [co:grid] | the local inequality on cells | `localPoinc_of_ref`, `form_rel`, `BorelJoinPoinc_localPoinc` | `Return/JumpGrid.lean`, `Stage/BorelJoinPoinc.lean` | same; `form_rel` is its use for the change of the form |
| §15.3 [co:reset] | the exponents after a correction | `jump_margins`, `jump_eventually` | `Return/JumpReset.lean`, `Return/JumpParams.lean` | equivalent: `jump_margins` has the tests after a correction, `jump_eventually` the numerical inequalities |
| (16.1) [pa:size] | sizes of a list | `size_eventually`, `IsListFrom.length_le`, `IsListFrom.length_ge`, `IsListFrom.dist_le`, `IsListFrom.nodup` | `Return/ListCount.lean`, `Return/Lists.lean` | same |
| §16.1 | the number of lists | `card_listFrom_le` | `Return/ListCount.lean` | same: at most 6(4(h + 1)⁴)ⁿ from each root |
| (16.2) [pa:goal] | the source space at the end | `pathSubspace_of_src`, `tp_space` | `Source/Prop12.lean`, `PathWarm/TpPath.lean` | same; the first derives it from the source tests at the end (`SrcGood`, `Source/Defs.lean`) |
| (16.3) [pa:tests] | the source and its fourth power | `srcI_eq` | `Source/Defs.lean` | definitions `srcU`, `srcGram`, `srcF`, `srcPhi`, `srcI`; `srcI_eq` is the identity I = μF |
| (16.4) [pa:initial] | the free source | `free_source` | `Source/FreeSource.lean` | same, with dimension at least (1 − δ)k |
| (16.5) [pa:edges] | inputs as sums over edges | `edge_rep` | `Source/Edges.lean` | same, with the lost dimension explicit |
| (16.6) [pa:slice] | two integrals over a slice | `slice_bound` | `Source/Slice.lean` | weaker: the last bound only, which is the one used |
| (16.7) [pa:ito] | the drift of the source functional | `src_drift` | `Source/Drift.lean` | same |
| (16.8) [pa:early] | the source on the first proposal | `super_growth`, `first_proposal`, `first_core` | `Source/Scalar.lean`, `Source/First.lean` | split; `first_proposal` takes (16.4) [pa:initial] as a hypothesis, which `free_source` proves |
| (16.9) [pa:stage] | the source on one stage | `stage_estimate`, `super_decay` | `Source/StageEst.lean`, `Source/Scalar.lean` | same, for every rate |

## Differences in §§4–5: the field and its response

**Uniqueness of the solution of (4.2) [eq:field].** The paper proves uniqueness with a gap of the analytic derivative. Lean has this form (`positiveRoot_unique`, `Flow/Root.lean`) with a gap 0 ≤ q < 1, and also a form that needs only a Hermitian matrix and β > 0 (`prop_asm_root_unique`, `Stage/PropAssemblyPath.lean`).

**The local branch.** The paper says that the solution continues locally as a smooth function. `positiveRoot_localBranch` (`Flow/Root.lean`) is this statement. `rootField_continuation'` (`Flow/BaseContinuation.lean`) gives the radius cV^{−a₀} and the gap (1 + q)/2 on the ball, and `rootField_jointDeriv_le'` (`Flow/RootJoint.lean`) polynomial bounds for the derivatives of orders 1–3. `flow_rootAlong` (`Flow/RootAlong.lean`) has the gap after one step. This is stronger, and the grid needs it: one step must stay inside the ball.

**The two maximal bounds (5.34) [eq-A5-5-127] and (5.35) [eq-A5-5-129].** They hold on the grid at every node, or every pair of nodes, that is reached. The hypotheses contain bounds for the derivatives of the field in the matrix and in time. For the time derivative these are of second order, because the drift is a cancellation between the time derivative and the Laplacian. The hypotheses are proved for the field of the paper and are not hypotheses of the final theorems.

**Two smooth tests (5.26) [eq-A4-4-99].** The cells are cut by a rounded partition of each circle, and the fixed list of moment bounds of the text is replaced by one bound of order 40. Both are choices inside the proof.

**Internal and formal points.** Constants for O(1) are explicit, the condition "𝔪 large" is a threshold for 1/γ, and 0 ≤ q is written out. The Fourier facts of §5.1 (orthogonality, Parseval, grid errors, crude decay) are stated in the files `Fourier/Torus.lean`, `Fourier/Riemann.lean` and `Fourier/Density.lean` in the form in which §12 uses them.

## Differences in §6: the spatial comparison

**The stopped comparison (6.3) [eq-A16-16-587].** On the grid it has two extra error budgets: one for the second-order part of a Gaussian step, and one for the change of the coefficients between neighboring nodes. Both are smaller than any power needed and are proved for the flow in `spatial_stoppedCompare_resp` (`Spatial/StoppedRun.lean`). On the run the comparison also stops at the first node at which the empirical bound (9.2) [eq-A17-17-632] fails; on the event of that bound this changes nothing.

**Statements on one leg and across returns.** For (6.1) [eq-B3-3-35], (6.3) [eq-A16-16-587] and both lines of (6.23) [eq-B3-3-77] the forms with the suffix `_resp` treat one leg without a return. They are special cases and must not be read as the statements of the paper. The statements across several returns are `legs_massDrift`, `legs_stoppedCompare`, `legs_gapLine` (`Unif/LegTrack.lean`), and `legs_empLine` and `masses_returns'` (`Unif/Returns.lean`). `legs_empLine` bounds the field minus its jumps; `masses_returns'` is the first line of (6.23) [eq-B3-3-77] with the initial error and the sum over the returns. There the state just before a return must still pass the tests, and the jump hypotheses (6.2) [eq-B3-3-36] are assumed on past events; §10 supplies them.

**The shell bound (6.21) [eq-A16-16-626].** The proof in the paper uses boxes with sides between Rℓ/100 and Rℓ/25 and allows rounding when ℓ is large. For small ℓ such a box can be smaller than one site. Lean uses integer sides that are at least one. The bound is the same, and it also holds for m = 0.

**The exponential moment of §6.2.5.** Lean first proves the integrated bound E e^{ΣY} ≤ 2^N (`grid_expMoment_chain`, `Grid/Restart.lean`); the paper states the bound conditional on the entrance. The conditional use is recovered by restricting to the event of the entrance.

**Internal and formal points.** Grid steps have length at most one, epochs begin at nodes, the window of the empirical line is ρ₀ ≤ 1/2, and cells are product rectangles whose sides are within fixed factors of ℓ. The maximal functions of §6.2.2 are defined on the lattice; their constants are explicit. The two estimates (6.10) [eq-B3-3-50] and (6.11) [eq-B3-3-51] carry premises (a bound for the step length in (6.10) [eq-B3-3-50], a positive number of nodes in both) that the proofs do not use.

## Differences in §7: the probe

**The crossing bound (7.4) [eq-A17-17-647].** The start (all ratios at most 1/8) and the hit (a ratio at least 1) are those of the paper (`GoodStart`, `Hit`, `SiteTest/Weights.lean`). The failure probability has the extra term 24e^{−N/2} from the discrete martingale, where N is the grid parameter. The amplitude must satisfy γA^{2(2+d)} ≤ γ₀, which the schedules of §9 satisfy.

**The injection (7.14) [eq-A8-8-276].** The paper has an error O_*(𝔪^{−1/2}) with a constant that depends on the largest amplitude. Lean writes C_*(A^{2+d}√γ + A^{2(2+d)}γ) with C_* independent of the amplitude. This is stronger and makes the order of the choices in §9.2.4 visible.

**Detection (7.24) [eq-A9-9-332] and the improvement (7.25) [eq-A17-17-649].** The law of the probe is that of N independent draws, each of a label and a complex Gaussian, as in the paper. The windows begin and end at nodes. The improvement needs the tests at the stopping node only on a further event; this is the grid form of "a new member may cross the threshold at the stopping time".

**Global smoothing (§7.2.5).** `probe_globalSmoothing` (`SiteTest/GlobalSmoothing.lean`) takes a kernel with value one at distance zero, decay of order k > 2, and the smoothing bound from 2 to 4; the constants are explicit. `globalSmoothing_ward` supplies the last bound from the 4/3 to 4 bound at a solution.

**Internal and formal points.** (7.9) [eq-A8-8-278] is stated for comparable product grids only, with the infimum over a cell instead of a representative. (7.16) [eq-A9-9-315] is an implication between numbers with a margin of 1/16. (7.20) [eq-A9-9-320] assumes a bound for c(B), as the text around it does.

## Differences in §8: the warm estimates

**The weighted inverse (8.1) [eq-A11-11-420], (8.2) [eq-A11-11-421].** The weighted L^p bound of the matrix called 𝓑 in the proof is stated for 1 ≤ p < ∞; the paper includes p = ∞. The bounds by directions are for real unit vectors. The later sections use only these cases.

**The final width (8.10) [eq-B9-9-354].** With left endpoint sums in the integral D_t, the lower bound for D_t^{−1/2} has the extra term −e^{δ/2}√F₀·mesh. It vanishes with the mesh.

**The diagonal noise (8.17) [eq-B8-8-335].** The convolution of the column bounds displayed just before it gives R_*^{2j−1}, one power too many. Lean separates the terms a = 1 and d = 1 and obtains (8.17) [eq-B8-8-335] as stated, for every R_* ≥ 4L₁ (`warm_diagNoise`, `Warm/Diagonal.lean`).

**The matrix barrier (8.13) [eq-B8-8-329].** It is stated for the frozen and truncated path, with failure probability relative to the event of the entrance. The Itô formula for a power of a matrix is replaced by one Gaussian step with an explicit error.

**Concentration (8.21) [eq-A12-12-487].** It holds for every Lipschitz constant and every bounded number of later draws given the past, with the constant 1/2 in the exponent.

**The bounds of the wide resolvent (8.9) [eq-B9-9-351].** `warm_wideBounds` (`Warm/Wide.lean`) has the extra hypothesis J₀ ≤ 𝔪. The proof does not use it, and it holds along the flow.

**Internal and formal points.** The o(1) of (8.4) [eq-A11-11-429] is an explicit error. The constants of (8.5) [eq-B7-7-302]–(8.7) [eq-B7-7-298] are hypotheses with names, and the cutoff energy is assumed for every center and side. The covariance bound after (8.12) [eq-B8-8-328] is stated for the real and the imaginary part, for two states whose variance is related as at two times of the flow. The three bounds (8.18) [eq-B11-11-417]–(8.20) [eq-B11-11-447] are separate and have a positive constant in place of ≲. The matrix lemmas of §8.4.2 are written for the Hermitian dilation.

## Differences in §9: continuation, sources and the legs

**The continuation theorem.** `flow_continuation'` (`Flow/Continuation9.lean`) starts from an entrance event of the past, for the base H₀ + diag Z. Its extra condition is that the last node of the whole grid, not only the final time of the theorem, is at most p = 1 + log V; the uses in the paper are inside this range. The high bounds use one constant in place of three.

**Compactness (9.7) [eq-A17-17-641].** The paper has it for every accuracy. Lean fixes a finite list of accuracies before the run, and every use needs only finitely many.

**The high bounds at the entrance (9.6) [eq-B19-19-708].** `highImprove_start` (`Flow/HighImprove.lean`) treats one order k and a constant amplitude; the paper allows the orders k and 4k. This is a special case. The legs of §9.2 use the general schedule in `leg_recovery` and its successors.

**Sources (9.12) [eq-A17-17-651] and pairs of sites (9.13) [eq-A17-17-652].** The standing assumptions of the section (comparable grid, positive imaginary part at the start, moment bounds of low order, the envelope (9.4) [eq-A17-17-634]) are explicit hypotheses. The pair estimate is proved first for sources with vanishing zeroth order and then combined with (9.12) [eq-A17-17-651]. After a restart at a later node the same bounds hold (`restart_sources`, `restart_sitePairs`). In the statement of `restart_sources` the constant is existential; the statement of `restart_sitePairs` has the coefficient 35 of 1 + i, and the regularizer e^{6(1+i)} belongs to its proof.

**One leg.** `leg_recovery'` (`Unif/LegRecovery.lean`) gives all tests of §9.2 on one leg: from an entrance with the ceilings (9.5) [eq-B19-19-706], the amplitude (9.6) [eq-B19-19-708] and the weights (9.20) [eq-B19-19-705], every test holds at every node before the stop, outside an event of conditional probability at most V^{−D}. Two more things are hypotheses at every node before the stop: the bounds for the cell masses, the form comparison (9.1) [eq-A17-17-631] and the compactness (9.7) [eq-A17-17-641] (together `LegComp`, in the same file), and an envelope for the field, that is, a bound for |ν| + 1/y at every site. The ceilings, the order, the weights and the amplitude are chosen in the order of §9.2.4. `leg_recovery_all` (`Inner/LegOrder.lean`) gives this for every large order k with ceilings that do not depend on k, as in the paper. The first entrance (`warm_entry`, `Unif/WarmEntry.lean`) and the entrance after a return (`restart_entry`, `Unif/RestartEntry.lean`) are separate theorems.

**The first entrance (§9.2.2).** The paper cuts the initial matrix by a sum over shells. Lean uses an exponentially weighted ℓ² bound of Combes–Thomas type. The constant of the cut is explicit: 2c_K + 4 + 2ε_i.

**Internal and formal points.** The failure probability of (9.11) [eq-B19-19-712] is V^{−D} for every D, in place of (1 + p)V e^{−b𝔪}; the two agree when the volume constant is small. The commutator bounds hold for all admissible orders. The nets and the extension from the net to the sphere have explicit constants.

## Differences in §10: sparse corrections

**The size of a correction.** The paper measures a correction by its rank r. Lean uses a charge κ that bounds the trace norms of the scattering matrix and is at most a multiple of the rank (`charge_of_rank`, `Return/Scatter.lean`). The paper allows this in §9.2.1 and §10.2. The ratio r/𝔪 becomes κ/𝔪.

**The state after a return, (10.9) [eq-B20-20-749]–(10.12) [eq-B20-20-752].** `transfer_root'` (`Return/AfterJump.lean`) is the full statement; `root_correct`, `transfer_form` and `after_jump` are its three parts, and each alone is weaker. The first line of (10.9) [eq-B20-20-749] is written as three bounds. The o(1) of (10.12) [eq-B20-20-752] is a tolerance ε₁ that is fixed before the thresholds; the uses take ε₁ = 10^{−12}. The constant A'_k may depend on ε₁ and on the other fixed parameters; in the paper it depends only on the geometry, k, A_n and S. The quantities that the paper chooses after A'_k, such as the ceilings of the next leg, are chosen after it in Lean too, so this does not matter. That the cells of the grid follow each other on the circle is an explicit hypothesis.

**Patched columns and cells, (10.15) [eq-B20-20-761]–(10.17) [eq-B20-20-763].** Lean states them for the patch of the cell that contains x, in the 4,c norm, and in one orientation of (10.16) [eq-B20-20-762]. The other orientation follows by symmetry. The step to the whole matrix is a separate comparison with error exp(−e^{2T}).

**The steps (10.18) [eq-B20-20-766], (10.19) [eq-B20-20-767], (10.21) [eq-B20-20-769] of the root correction** are lemmas of the proof (`Return/RootFixed.lean`, `Return/RootCorrect.lean`), not conclusions. The conclusions are the unique positive solution, (10.20) [eq-B20-20-768] and (10.9) [eq-B20-20-749].

**The path estimate (10.3) [eq-B21-21-796]–(10.5) [eq-B21-21-798].** `path_est` (`Legs/PathEst.lean`) starts from a floor b and a coefficient H/2 and gives the floor (b/2)e^{−εa} and the coefficient H at every node, and 2H/5 after one unit of time. The product over whole unit intervals in the middle of (10.4) [eq-B21-21-797] is not stated; only its two ends are used. The drift of the ratio on one grid step is −U/2 + H/16 instead of −U/2 + H/32 in (10.6) [eq-B21-21-802]. The margin of the unit resets still closes. The generator inequality with H/32 is `U_drift` (`Return/PathDet.lean`).

**Locality (10.22) [eq-B20-20-781].** It is written for the quadratic form of every vector supported in the smaller neighborhood, instead of for every eligible list.

**The envelope (10.26) [eq-B22-22-810].** `restart_envelope'` (`Unif/Envelope.lean`) proves it for a restart from any node, conditional on the past, and at every node before the stop, where the paper has the integer times. The bounds for log y and for ν are two inequalities. The failure probability is V^{−D} when p/𝔪 is small.

## Differences in §§11–12: the free matrix

**The free equation (Lemma 2 [fr:root]).** The paper finds the solution with Brouwer's theorem in the window |E| ≤ M^{−.003}. Lean moves a disk by a holomorphic map and uses the contraction it gives (`freeRoot_budget`, `Free/Central.lean`). `freeRoot_central` gives, for each a > 0 and each ε > 0, for 𝔪 large, L ≥ 𝔪⁴ and |E| ≤ 𝔪^{−a}, exactly one solution, the asymptotics (12.1) [fr:exp] with error ε, and |α − E| ≤ γ/2. At E = 0 the logarithm is that of 𝔪 instead of M. The relation η = 1/K is the definition of z.

**The free gap (Lemma 3 [fr:gap]).** `freeGap` (`Free/GapLower.lean`) is for |E| ≤ 𝔪^{−.003}, an even side and L ≥ 𝔪⁴; `rg_freeGap` (`Free/GapCentral.lean`) replaces .003 by any a_E > 0, with constants that depend on a_E. The proof gives an explicit lower constant (1/6144000000); the statement only says that a positive constant exists.

**The kernel (Lemmas 4–6).** The main forms hold for all 0 < η, |α| + η ≤ r₀ and η²L ≥ 1, with 1 + |log η| in place of Y. They need neither the free equation nor the restriction |E|/η ≤ Λ². At the solution of Lemma 2 they give the bounds of the paper. The three bounds of (12.8) [fr:pert] without a weight are in `realKernel_map`; `realKernel_bound` (`Free/Real.lean`) has all four.

**The chart bound (12.5) [fr:chart].** Lean proves decay of order 2 in the last factor, for functions with eight bounded derivatives; the paper has every order N. Both uses in the proof of Lemma 4 need only order 2. The oscillatory integral behind it is a separate lemma (`oscillatory_second_deriv_le`, `Free/Oscillatory.lean`).

**Internal and formal points.** The density of states, the grid errors, the decay on ℤ² and the exact sum over periodic images are separate lemmas with explicit constants (`Fourier/`, `Free/KernelPlane.lean`). The blocks in the proof of Lemma 6 are grouped by the sum of the two dyadic indices.

## Differences in §13: Proposition 7

**The statement.** `cl_out'` (`Evol/Prop7Final.lean`) says: given a_E, c_g and C_g, there are the constants of the proposition, such that for every large 𝔪, every side with 𝔪⁴ ≤ l ≤ 𝔪^{C_L}, every energy with |E| ≤ 𝔪^{−a_E}, every base 𝔟 as in convention 4, and every grid that ends at a time at most 10^{−10} log 𝔟 and has a fine mesh, the event `ClGood'` has probability at least 1 − 𝔪^{−D_*}. `ClGood'` (`Evol/Prop7.lean`) is the intersection of four events:
- `LateGood`: the solution continues; (13.3) [cl:comparison] and (13.4) [cl:envelope] hold and (1 − Q)^{−1} is bounded at every node; the two integrals are left endpoint sums;
- `SmoothSplit`: the splitting (13.5) [cl:smooth] at the nodes of the second half of the time;
- the primitive tests at the last times, with a tolerance 𝔟^{−d₀/100};
- `PassiveBound`: (13.6) [cl:passive] at the last node.

**Its hypotheses.** The free solution and the free gap for all sizes between 𝔪^{1/3} and 𝔪 (`FreeGapRange`, `Evol/Passive.lean`) are hypotheses of `cl_out'`. Lemma 2 and Lemma 3 supply them in the window |E| ≤ 𝔪^{−.003} (`freeGapRange_window`, `Stage/Window.lean`). The paper needs the smaller sizes as well, because (13.6) [cl:passive] compares the matrix with first proposals of smaller variance.

**The implicit function argument.** The claim that the solution continues is made on an explicit ball, with an explicit bound for the inverse and the derivatives (`contStep_branch`, `Evol/RootBranch.lean`; `baseStep_branch`, `Stage/BaseBranch.lean` for a general base).

**The bounds (13.27) [cl:mixture] and (13.28) [cl:typical].** In the paper the suprema run to log T₀. The proof controls them only up to the common stopping time, so they must stop there. Lean states both for the stopped solution (`typ_mixture`, `typ_pair`). This is what (13.29) [cl:pair] uses.

**The compact part (13.36) [cl:compact].** The constant in the definition of z_b is not the constant C_* of (13.33) [cl:fixed]; the paper uses one letter for both. In Lean they are different constants, and the second is chosen after the first.

**The noise test for ν.** The test for the martingale of the field must be a test of y·u, the noise of ν in (13.2) [cl:coeff], and not of u. Lean tests y·u. The bound is the same because y is bounded above and below.

**The triangular system.** For (14.6) [wa:triangular] the paper lists three estimates of §13. The proof also needs the mixed bound (13.8) [cl:mixed], and Lean uses it.

**Stops and barriers.** The stopping times of §§13.4–13.9 are the first nodes at which one of finitely many tests fails, and the barriers that are broken lines in the paper are smooth functions. (13.34) [cl:barriers] is proved in an additive form of its event.

**Weaker auxiliary forms.** (13.10) [cl:row] and (13.11) [cl:forms] are for real test functions; (13.41) [cl:heat] assumes that ℓ is at most a power of 𝔪; the injection behind (13.39) [cl:drifts] has Y^{−δ/4} in place of Y^{−δ/2}. Each is the case that the proof uses.

**Internal and formal points.** The estimates at one state assume polynomial bounds for the entries (`PolySize`), which the truncation gives. For a general base matrix the constants do not depend on the base. Logarithms such as 1 + log l stand for 1 + Λ. The one-step expansions, the inverses along the path and the passage from a deterministic time to a node have explicit errors that a fine mesh makes small. The levels in the tests are parameters, and the sums over the powers of Q have constants that grow like 4^j.

## Differences in §14: Proposition 8

**The statement.** `prop_stage` (`Stage/PropClosed.lean`) proves `StageProp''` (`Stage/AsmStmts.lean`) for every a_E, c_g, C_g > 0, with the hypotheses of Proposition 7 on the free solution and the free gap. Lean assumes 𝔪^{32} ≤ l (`StageFrame`, `Stage/StepBundle.lean`), where the paper has M^{31} = o(side). This is a stronger hypothesis. It suffices, because the squares of the construction are much larger: their side is of order M^{30C₁}. The order of the constants is:
1. C_a, B_c, B_*, C_P;
2. for every A_b: the functions C_{m'} and C'_{v'};
3. for every M_o, B₀, D_* and the constants of the corrections: two rates a_* < a_end, an exponent 0 < b < 1, and a least length L₀^*;
4. for every L₀ ≥ L₀^*: the number of powers, the constants of the errors and of the mesh, and the threshold 𝔪₀.

**The conclusion.** There are tests that at each stage depend only on the past and on the draws of that stage. For every family of allowed corrections that depends on the past:
- the event of the start has probability at least 1 − 2𝔪^{−D_*};
- given the past, each stage is rejected with probability at most 𝔪^{−D_*};
- as long as no stage is rejected, (14.2) [wa:ordinary] and the lines of (14.3) [wa:spatial] for all times hold at every node and at the state before every correction, the later lines of (14.3) [wa:spatial] and the bounds of J_{m'} hold from time 31 log 𝔪 on, and the last line of (14.3) [wa:spatial] and (14.4) [wa:terminal] hold at the final node.

The family must consist of allowed corrections on every history. A family that is allowed only on the accepted histories is covered by setting it to zero on the others.

**Two rates.** The paper has one rate a_* in (14.3) [wa:spatial]. Lean has the rate a_* at every node and a larger rate a_end at the state before every correction. The corrections consume the difference. Both are fixed before L₀.

**What may be installed.** (15.1) [co:metric] gives the metric on each copy as an equality. Lean asks only that the metric is at least its part on the own copy. This is a weaker hypothesis on the correction, so the proposition covers the paper's case.

**The constant in (14.5) [wa:power].** The constant on the right is 2C + 1 in Lean, not the constant C₀ of the hypothesis: the proof bounds two terms by C₀ and has a remainder. The number of the power is the smallest integer that is at least 3.2·10¹⁵·A_b (`wa_power_frame`, `Stage/Scalar.lean`). It replaces a condition on qd that is written for the base M.

**The tests.**
- The tests of the rows have the tolerance 𝔟^{−d/200} for every power; the paper has M^{−d/100} for the first ones. The weaker test is enough for (14.6) [wa:triangular].
- The increment test of the first stage belongs to the event of the start, because the first correction depends on it.
- There is no test for stages after the last correction; none is used there.
- On the grid the second-order part of a Gaussian step has its own test.

**The remainders.** The o(1) in (14.2) [wa:ordinary] is CY^{−.15} + 𝔟^{−ϑ}. The initial ratio of the fixed shift is at most 1/2 instead of o(1), and the fourth moment that enters the recursion for the displacements is at most 1/32. Fourth moments of higher order are bounded from the first node after time 31 log 𝔪. The cutoff energy is stated for piecewise linear cutoffs, which are the ones in the proof, and must not be cited for general Lipschitz cutoffs. After a correction the norm of Q is at most (1 + 3t)(‖Q‖ + ξ), where t is the radius of the ball of §15.

**One record for two ranges.** The eleven steps of §§14.2–14.9 are proved for a record of assumptions on the free matrix (`UnitFrame`, `Stage/UnitFrame.lean`). The central range satisfies it by Lemma 3 (`centralFrame_ok`, `Stage/CentralFrame.lean`). The transition range of §20 uses the same steps, where the paper describes only the changes.

**Two extended forms.** Later sections use facts that the paper reads from the proof of Proposition 8. `rg_central_export` (`Regrade/CentralExport.lean`) adds bounds for late times: a bounded mixed norm of C from time 51 log 𝔪 on, and polynomial bounds for G^{−1} and 1/β at every node. It takes the eleven steps of §§14.2–14.9 as a hypothesis; `prop_units` (`Stage/PropClosed.lean`) proves them. `cen_run` (`Regrade/CentralCausal.lean`) gives a stage run in which the accepted histories are described by tests on the past and on the draws of the stage, and has no such hypothesis.

**Internal and formal points.**
- The smoothing step uses the number V = (4/c_g + 1)l² in place of l², and errors with explicit powers of V that the mesh absorbs.
- The bounds at the time s₀ are explicit negative powers of 𝔟 in place of o(1).
- For powers j above a fixed number the dimension is used, with the factor 3l.
- The small exponents and lengths of §§14.6–14.9 are chosen in the order of the paper, and the conditions between them are written out.
- The pair tests of §14.9 are proved for every exponent 0 < b < 1.
- (14.10) [wa:displacement] is proved with the length factor frozen and a damping j + 200.

## Differences in §15: Proposition 9 and Lemma 10

**The decomposition.** `commonJumpSplit_of` (`Return/CommonJumpCut.lean`) gives the split of a correction into a small part and a part of small rank; the rank is bounded by the sum that the paper bounds next. `trace_le` and `rank_le` (`Return/CommonJumpRank.lean`) bound this sum and the rank as in (15.2) [co:rank], from a bound for the diagonal of Z², which (15.7) [co:diag] gives. The norm of the installed small part is `install_norm_le` (`Return/CommonJumpCut.lean`) with the lower bound `compress_lower`. `split` holds for every positive definite metric. Both parts are Borel functions of the correction, for a fixed metric (`measurable_phi`, `Return/CommonJumpRank.lean`), and vanish with it (`phi_zero`, `Return/CommonJumpCut.lean`).

**The state after the correction.** `jump_rest'` (`Return/JumpRest.lean`) gives (15.3) [co:active], (15.4) [co:passive] and (15.5) [co:weighted] at one correction. Its hypotheses are the bounds of the state before the correction (`JumpHyp`), the local inequality on cells (`LocalPoinc`), and the geometry of the cells (`CellGeom`). `JumpHyp` contains L ≥ 𝔪^{32}, where the paper has ℓ = o(L) with ℓ ≤ M^{31+o(1)}. The local inequality follows from (15.17) [co:grid] by `localPoinc_of_ref` (`Return/JumpGrid.lean`). The small parameter is ξ = 𝔟^{−b_j}, and the exponential rate is at most a_*κ_w/(1600A_b).

**No continuous branch.** The paper follows the solution along tΔ, 0 ≤ t ≤ 1. Lean proves that there is exactly one solution in a small ball around the old one, and defines the state after the correction by it (`jumpState`, `jumpState_spec`, `Return/JumpDefs.lean`). The theorem therefore does not say that the two solutions are joined by a path; only uniqueness in the ball is used later, and the new imaginary parts are positive.

**The errors.** Errors such as δM^{65κ_w} become C·K_Qρ^{13}(δ + t), where ρ stands for M^{5κ_w} and t for the radius of the ball. One intermediate power is larger than in the paper; the exponents still close (`jump_eventually`, `Return/JumpParams.lean`).

**Signs.** The bounds of the jump of Q are used in a form that requires the bounds to be nonnegative (`JumpActive'`, `Return/JumpDefsSigned.lean`). An operator bound with a negative right side is not a contradiction in the way it is written in Lean, so the condition has to be stated. The hypothesis 0 < 𝔪 is written out for a similar reason.

**The source space (Lemma 10 [co:source]).** `source` (`Return/SourceSpace.lean`) has a general threshold τ and a general size ε of the correction. The lost dimension is at most a constant times Bk/τ, where B is the bound (15.7) [co:diag] for the diagonal. With τ = M^{b_s/2} and ε = M^{−b_s} this is (15.18) [co:sourceout]. `source_pair` (`Source/PairJoin.lean`) is the form for a source with its normalizer, used along the stages.

## Differences in §16: lists and Proposition 12

**Lists (Definition 11 [pa:lists]).** The length of an interval is its number of sites, an integer from H/3 to H. "All sites lie in one lift" means that the projection from ℤ² to the square is injective on the list, when 2n(2h + 1) < L (`IsListFrom.injOn_toSite`, `Return/Lists.lean`).

**Proposition 12 [pa:prop].** `prop_pa` (`Source/Prop12.lean`) proves `PropPa` (`Source/Defs.lean`).
- The dimension k − o(k) becomes at least (1 − δ)k for every δ > 0 fixed in advance.
- The start fails with probability at most 2𝔪^{−D_*} + 1/1000. Each stage is rejected with probability at most .495, conditional on every event of the past.
- The conclusions of Proposition 8 are part of the statement, because the tests are taken together.
- The energy satisfies |E| ≤ 𝔪^{−a_E} and |E| ≤ 3𝔟^{−.003}, and the lengths of the lists are in the window `ListWin`.
- As in Proposition 8, Lean assumes 𝔪^{32} ≤ l (`StageFrame`, `Stage/StepBundle.lean`), where the paper has M^{31} = o(side); the squares of the construction have side of order M^{30C₁}.
- The final space is a real subspace of ℝ^k of dimension at least (1 − δ)k, with Im G ≥ c/Y on it, as in (16.2) [pa:goal] (`PathSubspace`, `PathWarm/PathGram.lean`).

**Lists chosen from the past.** The list is fixed before the first proposal. `jfb_random` (`Source/Prop12.lean`) extends a bound that holds for every fixed list to a list that depends on the past.

**The free source (16.4) [pa:initial].** The dimension is (1 − δ)k for large 𝔪, and the bound for F is C(log Y)⁴/Y, as in the paper. A list is cut where its slope changes by more than 4. The dimension lost by this and by the sum over edges (16.5) [pa:edges] is explicit: at most C(k/D + q + 1), q the number of cuts.

**The stages (16.8) [pa:early], (16.9) [pa:stage].** The stochastic integrals are stopped sums with coefficients that depend on the past. (16.6) [pa:slice] is stated as its last bound. The last stage starts from a fourth moment below a small constant, instead of o(1).

**Internal and formal points.** The slopes along a list have total variation at most 2n(2h + 1). A direction with an eigenvalue of the Gram matrix outside the window is removed, and each removal lowers a fixed quantity by a definite amount. The mean change of the source on one grid step has an additive error δ/V. The Gram matrices before and after a correction are compared as quadratic forms.

## Other routes in §§4–16

**Discrete time instead of Itô calculus.** This is the main change of method, and it concerns every probabilistic statement of the range. Itô's formula is replaced by a one-step Gaussian Taylor expansion. The maximal inequalities are those of Doob, Azuma and Freedman, the exponential martingale of a matrix (through its trace exponential), and the hyperbolic cosine of a matrix. Gronwall's inequality and the variation of constants are discrete sums (`Grid/Dilation.lean`). The files are in `Grid/`. The reason is that the Itô calculus for matrices and the strong solutions needed here are not in the version of Mathlib used here; only the laws at the nodes enter the later sections.

**Existence of solutions.** The free equation is solved by a contraction, not by Brouwer's theorem. Along the path and at a correction the solution is found by a Newton–Kantorovich step in an explicit ball.

**The free gap.** The lower half of (12.2) [fr:freq] is proved with sums over the grid of frequencies (counting and harmonic sums) and not through integrals over the torus.

**The low modes, §5.1.** The estimates for a fixed regular energy in §5.1 are not stated separately in Lean. The central range uses Lemmas 2–6. The transition range uses its own free estimates, (19.2) [ts:root] and (19.3) [ts:freq] (`ts_free`, `PathWarm/Free.lean`), which contain a fixed regular energy as a case.

**The passive diagonal (13.6) [cl:passive].** The paper bounds the free diagonal through the density and a Poisson kernel. Lean uses the expansion from the proof of Lemma 2 for small spectral parameters (`passive_freeDiag`, `Evol/PassiveTools.lean`) and the bound 1/u for the others.

**High ratio |E|/η in §13.3.** The barrier is a smooth function instead of a broken line, and the error in (13.3) [cl:comparison] there is a power of log 𝔪 (`cl_highRatio`, `Evol/HighRatio.lean`).

**The mixture (13.27) [cl:mixture].** It is proved in discrete time: one Gaussian step on a small ball, errors controlled by the mesh, a discrete Gronwall sum, and Doob's inequality for each row.

**The correction in §15.** The continuation in t is replaced by a fixed point in a ball, as described above. The inequality (15.11) [co:sand] is proved for the solution in the ball.

**The first entrance in §9.2.2.** A weighted ℓ² estimate replaces the sum over shells.

## Results of §§4–16 without a Lean statement of their own

Every numbered lemma, proposition and definition of the range has a Lean statement. The following displayed formulas have none. They introduce notation or are steps inside a proof.

| paper | what it is | where it appears in Lean |
|---|---|---|
| (4.4) [eq:orders] | bounds that a regular solution must satisfy | hypotheses of the later statements, for example in `EntranceHigh` and `ContGood` |
| (5.1) [eq-A3-3-22], (5.2) [eq-A3-3-23], (5.3) [eq-A3-3-24], (5.4) [eq-A3-3-25] | the free kernel at a fixed regular energy | Lemmas 3–6 near the center; (19.2) [ts:root], (19.3) [ts:freq] at regular energies |
| (5.6) [eq-A3-3-37]–(5.8) [eq-A3-3-48] | steps in the proof of (5.2) [eq-A3-3-23] and (5.4) [eq-A3-3-25] | the chart bound (12.5) [fr:chart] and the periodization in `Free/Kernel.lean` |
| (5.9) [eq-A4-4-65], (5.10) [eq-A4-4-66] | notation of the response section | the structure `RespData` and its fields |
| (5.19) [eq-A4-4-81], (5.24) [eq-A4-4-94], (5.25) [eq-A4-4-97], (5.27) [eq-A4-4-100]–(5.32) [eq-A5-5-121] | identities and estimates inside the proofs of (5.18) [eq-A4-4-80], (5.22) [eq-A4-4-91], (5.23) [eq-A4-4-92], (5.26) [eq-A4-4-99] and (5.34) [eq-A5-5-127]–(5.36) [eq-A5-5-143] | auxiliary lemmas of the same files |
| (6.16) [eq-B3-3-63] | the interpolated field on one epoch | a step in the proof of (6.17) [eq-B3-3-42] |
| (7.21) [eq-A9-9-322]–(7.23) [eq-A9-9-324] | mean and centered output of the probe | steps in the proof of (7.24) [eq-A9-9-332] |
| (8.3) [eq-A11-11-428] | the quantities E_b and D_b | the definitions `colE` and `colD` |
| (9.17) [eq-B19-19-700] | the total charge is small | a hypothesis on the returns |
| (10.2) [eq-B21-21-1678] | the stopped coefficient conditions | the definition `RespGuard` |
| (14.9) [wa:hs] | the Hilbert–Schmidt bound for the fixed shift | a step in the proof of `fixedShift_holds` |

# Part III. The returns, the paths and the two volumes

This part covers §§17–34 of the paper (TeX lines 7921–15900): the passage from primary squares to one host, the tests at a return, the estimates for short paths, Proposition 19 [prop:sharp] and its proof.

## Conventions of this part

- **Relations.** "Same": the same statement up to notation. "Equivalent": another form with the same content, usually with explicit constants. "Stronger" and "weaker" compare the Lean statement with the paper's; each weaker form is discussed under "Statement differences". "Split": several theorems together give the statement.
- **Names.** Names are given without the common prefix `Anderson2D.`, and files relative to the folder `Anderson2D/`. A name on the row of a formula is a theorem, or the definition in which the formula is written down when the row says "definition".
- **Time grid.** The evolutions run on a finite time grid with independent Gaussian increments, not in continuous time. A stochastic differential inequality is stated for one grid step or in summed form, with an explicit remainder, and a stopping time is a stopping index. The mesh is a high negative power of the volume, chosen after all other constants.
- **Two bases.** The trial mass `𝔪 = 1/γ` and the base `𝔟` of the small powers are separate variables with `𝔟 ≤ 2𝔪` and `𝔪 ≤ 𝔟^A`. In §§19–22 the paper has `𝔟 = M`; the uses in §§27, 28 and 34 have `𝔟 = D = M^{.0001}`, which §24 describes as a change of base.
- **Asymptotic notation.** An `o(1)` is an explicit small quantity, or "at most `δ` for all large `M`" with `δ` arbitrary. `C_*` is a constant chosen before the parameters that follow it in the theorem. "With overwhelming probability" is a bound `V^{−D}` or `𝔪^{−D}` with `D` arbitrary.
- **Prescribed corrections.** The tests of a stage are sets that may depend on the past only. They are chosen first, and the statements then hold for every admissible family of corrections. In the paper the corrections of Proposition 9 [co:jump] are inserted directly.

## Table of statements

### §17

| paper | Lean | file | relation |
|---|---|---|---|
| Lemma 13 [as:entrance] | `Host.entrance`, `Host.host_root`, `Host.spatial_transfer`, `Host.host_clip` | `Host/Entrance.lean`, `Host/Patch.lean`, `Host/Transfer.lean` | same content, written with explicit scales; see "Lemma 13" below |
| (17.1) [as:dist] | `Host.gaussCost_bound`, `Host.costConst` | `Host/Cost.lean` | stronger: `c₀ = 1/8`, an explicit `C₀`, any mass `p₀ ∈ (0, 1]`, and the bound `√(2 log(1/p₀))` of the mean distance in the same theorem |
| (17.2) [as:spatial] | `Host.SpatialBounds`, `Host.spatial_global`, `Host.spatial_transfer` | `Host/Spatial.lean`, `Host/Transfer.lean` | split: the form of the bound, the global mixed norm from the weighted one (constant 123), the passage to the host |
| (17.3) [as:form] | `Host.FormEquiv`, `Host.form_upper`, `Host.form_lower` | `Host/Form.lean`, `Host/Lower.lean` | split into the two inequalities; another proof |
| (17.4) [as:local] | `Host.green_decay` | `Host/Resolvent.lean` | stronger: prefactor `4/β` in place of `4Z²`, and the pencil is shown to be invertible |
| (17.5) [as:inverse] | `Host.inverse_decay` | `Host/Inverse.lean` | equivalent, with `θ' = Z^{−34}` and `91 Z^{68}`; the invertibility of `I − Q` is part of the conclusion |
| (17.6) [as:overlap] | `Host.green_overlap`, `Host.ChartPair`, `Host.green_compare`, `Host.green_compare_weighted`, `Host.green_tail`, `Host.root_compare` | `Host/Resolvent.lean`, `Host/Compare.lean` | the identity is the first theorem, for every matrix `J`; the estimates that the paper draws from it are the others, with explicit errors at every depth `r` |
| (17.7) [as:clip] | `Host.clip`, `Host.ClipBound`, `Host.host_clip` | `Host/Form.lean`, `Host/Lower.lean`, `Host/Entrance.lean` | stronger in the tail level (every `α > 0`); on one torus and on the host only for grids whose cells are in cyclic order |

### §18

| paper | Lean | file | relation |
|---|---|---|---|
| Lemma 14 [re:joint], (18.11) [re:failure] | `Return.joint_failure'`, `Return.JointFailureBound`, `Trans.ord_joint_block` | `Return/Joint.lean`, `Return/JointSteps.lean`, `Trans/OrdFailJoint.lean` | equivalent, with explicit thresholds; the second theorem has no cutoff of the increment in the event; see below |
| (18.1) [re:rank] | `Unif.OrdComp`, `Unif.Separated` | `Unif/Ordinary.lean` | definitions, with one polynomial bound `K_pol` for support, norm, range and row sums |
| (18.2) [re:tests] | `Return.InverseTests` | `Return/TransferData.lean` | definition, with free factors in place of `e^{5τT}` and `e^{−2τT}` |
| §18.2 [re:uniform] | `Unif.unif_estimates`, `Unif.unif_estimates_retGood`, `Inner.runUnif_retGood_all'`, `Unif.uniform_legGood`, `Unif.restart_sources''`, `Unif.restart_sitePairs`, `Unif.restart_envelope'` | `Unif/UnifEstimates.lean`, `Inner/RunUnif.lean`, `Unif/UnifLegGood.lean`, `Unif/RestartSources.lean`, `Unif/RestartSitePairs.lean`, `Unif/Envelope.lean` | split; one event outside conditional probability `V^{−75}`; the third theorem gives every large order `m'`, as the paper does |
| (18.3) [re:errors] | `Unif.uniform_compare_legs'` | `Unif/UniformCompare.lean` | equivalent: an arbitrary accuracy `e₀`, with the volume, jump and rank coefficients chosen after it |
| (18.4) [re:masses] | `Unif.masses_returns'` | `Unif/Returns.lean` | split: the jump bounds (10.9) at the returns are premises here, and `Unif.unif_estimates` supplies them |
| (18.5) [re:protected] | `Return.JointProtected` | `Return/Witness.lean` | weaker: the first inequality only, which is the one that the proof of Lemma 14 uses |
| (18.6) [re:dynamics] | `Unif.dynamics_step` | `Unif/Dynamics.lean` | equivalent: one grid step, with the remainder `δ^{3/2}V^{C'}(R' + F^{1/2})` |
| (18.7) [re:local] | `Return.joint_localize` | `Return/Localize.lean` | stronger: a free rate, and every field whose imaginary part has a positive lower bound |
| (18.8) [re:witness] | `Return.joint_witness_of_fail'` | `Return/Witness.lean` | equivalent, with explicit smallness conditions |
| (18.9) [re:diagonal] | `Unif.diagonal_sq` | `Unif/Diagonal.lean` | its random part: the sum of squares of the native potential along a chain, for `h ≥ 1`, with `p + n(h + 1)²` for `p + nh²` |
| (18.10) [re:rectangle] | `Unif.rectangle`, `Unif.extraction` | `Unif/Extraction.lean` | stronger: arbitrary upper bounds in place of the two maxima; `2H ≤ h` in place of `h/H → ∞` |
| (18.12) [re:compare], (18.13) [re:smallball] | `Return.joint_compare'`, `Return.smallBall_of_protected`, `Return.joint_cover'` | `Return/JointCompare.lean`, `Return/JointSteps.lean`, `Return/JointCover.lean` | split; explicit constants |

### §19

| paper | Lean | file | relation |
|---|---|---|---|
| Proposition 15 [ts:clean] | `PathWarm.ts_clean`, `PathWarm.ts_free`, `PathWarm.TsFree` | `PathWarm/TsClean.lean`, `PathWarm/Free.lean`, `PathWarm/Defs.lean` | equivalent on the grid, for two bases; see below |
| (19.1) [ts:range] | `PathWarm.TsWindow` | `PathWarm/Defs.lean` | definition; the lower end of the window is halved, so the results are stronger |
| (19.2) [ts:root] | `PathWarm.TsRoot`, `PathWarm.reg_root`, `PathWarm.zero_root` | `PathWarm/Defs.lean`, `PathWarm/RegRoot.lean`, `PathWarm/ZeroRoot.lean` | split into the regular part and the part near zero energy |
| (19.3) [ts:freq] | `PathWarm.TsGapAux`, `PathWarm.TsGapOrig`, `PathWarm.reg_gap`, `PathWarm.zero_gap` | `PathWarm/Defs.lean`, `PathWarm/RegGap.lean`, `PathWarm/ZeroGap.lean` | split in the same way, and into the bounds at every trial size and those at the original variance |
| (19.4) [ts:flow] | `PathWarm.ts_compare` | `PathWarm/TsCompare.lean` | equivalent: outside probability `𝔪^{−D}` at every grid node of `[0, s₀]`, the integral of `b` written as a Riemann sum |
| (19.5) [ts:width] | `PathWarm.ts_row`, `PathWarm.ts_width` | `PathWarm/TsRow.lean`, `PathWarm/TsWidthTrials.lean` | split: the first bound and the other four |
| (19.6) [ts:convert] | `PathWarm.freeJ0` | `PathWarm/Defs.lean` | only the last entry, as a definition; the change of units is used inside the proofs |
| (19.7) [ts:reg-fourth] | `PathWarm.reg_fourth` | `PathWarm/RegFourth.lean` | same |
| (19.8) [ts:flat] | none | – | no Lean statement; a remark on `E = 0` that no proof uses |
| (19.9) [ts:initial] | `PathWarm.zero_fourth` | `PathWarm/ZeroFourth.lean` | the right side is `C(1 + log 𝔪)²/\|E\|`, weaker than the middle term of the paper; it gives the same last bound `𝔟^{.0031}` |

### §20

| paper | Lean | file | relation |
|---|---|---|---|
| Proposition 16 [tw:warm] | `PathWarm.tw_warm`, `PathWarm.TwWarmStmtP`, `Regrade.rg_path_export` | `PathWarm/TwWarmClosed.lean`, `PathWarm/StartPot.lean`, `Regrade/PathExport.lean` | the tests are chosen before the corrections, for every admissible family of corrections; weaker in three points; see below |
| (20.1) [tw:caps] | `PathWarm.twA`, `PathWarm.twBflat`, `PathWarm.tw_capHyp` | `PathWarm/TwCaps.lean` | definitions, and the properties of the caps that the proof uses |
| (20.2) [tw:bounds] | `PathWarm.TwBounds`, `PathWarm.TwGood`, `PathWarm.twWarmBounds_good` | `PathWarm/TwCaps.lean`, `PathWarm/TwWarmStmt.lean`, `PathWarm/TwWarmBounds.lean` | equivalent, with an explicit `Δ` for `o(1)` |
| (20.3) [tw:margin] | `PathWarm.tw_margin`, `PathWarm.twLines_caps` | `PathWarm/TwCaps.lean`, `PathWarm/TwLines.lean` | equivalent |
| (20.4) [tw:form] | `Stage.FormSymbol`, `Stage.formSymbol_of_frameSymbol` | `Stage/FrameSymbol.lean` | same, with explicit constants, for `e^s ≥ max(2, Y)` |

### §21

| paper | Lean | file | relation |
|---|---|---|---|
| Proposition 17 [tr:rank], (21.1) [tr:cost] | `PathWarm.tr_rank_det'`, `PathWarm.TrSetsStmtP`, `PathWarm.tr_sets_red` | `PathWarm/TrRank.lean`, `PathWarm/TrSetsProb.lean` | split: a deterministic rank bound at a state with (21.2), and the probability that (21.2) holds at every join; stronger in the class of corrections; see below |
| (21.2) [tr:sets] | `PathWarm.TrSets`, `PathWarm.trSets_of_caps` | `PathWarm/TrSets.lean`, `PathWarm/TrWidth.lean` | same |
| (21.3) [tr:sand] | `PathWarm.tr_sand` | `PathWarm/TrSets.lean` | same |
| (21.4) [tr:inputs] | `PathWarm.TrInputs`, `PathWarm.tr_inputs` | `PathWarm/TrSets.lean` | equivalent, with explicit powers |
| (21.5) [tr:caps] | `PathWarm.TrCaps`, `PathWarm.tr_start` | `PathWarm/TrSets.lean`, `PathWarm/TrWidth.lean` | same |
| (21.6) [tr:width] | `PathWarm.tr_width` | `PathWarm/TrWidth.lean` | same |
| (21.7) [tr:insert], (21.8) [tr:drift] | `PathWarm.trGen_V`, `PathWarm.tr_gen`, `PathWarm.TrDrift`, `PathWarm.tr_drift` | `PathWarm/TrGen.lean`, `PathWarm/TrSets.lean`, `PathWarm/TrDriftProb.lean` | split: the generator at one state, and the inequality along a stage in integrated form |
| (21.9) [tr:ratios] | `PathWarm.tr_ratios`, `PathWarm.trRho_mul_le` | `PathWarm/TrRatios.lean`, `PathWarm/TrSets.lean` | its consequence: the caps (21.5) hold with factor 2 at every node and with ratio `.55` at the end of the stage |
| (21.10) [tr:square] | `PathWarm.tr_square` | `PathWarm/TrRatios.lean` | same |
| (21.11) [tr:compress] | `PathWarm.tr_compress` | `PathWarm/TrCompress.lean` | stronger: every set of sites and every map to cells |
| §21.6 | `PathWarm.tr_restart` | `PathWarm/TrRestart.lean` | stronger: every correction that (15.1) [co:metric] allows, and the fixed point is part of the conclusion |

### §22

| paper | Lean | file | relation |
|---|---|---|---|
| Proposition 18 [tp:path] | `PathWarm.tp_path`, `PathWarm.TpPathStmt`, `PathWarm.path_prop_closed`, `PathWarm.path_gram` | `PathWarm/TpPathClosed.lean`, `PathWarm/TpPath.lean`, `PathWarm/PathGram.lean` | for `k ≤ 𝔪^{.99}`; weaker at the start; the free Gram argument, for `k ≤ 𝔪`, is a separate theorem; see below |
| (22.1) [tp:chart] | none | – | a step in the proof of `PathWarm.path_gram` |

### §23

| paper | Lean | file | relation |
|---|---|---|---|
| Proposition 19 [prop:sharp] | `sharp_entry`, `sharp_spectral` | `Statement/Main.lean` | one theorem for each row of (23.1); see "Proposition 19 in detail" |
| (23.1) [sharp:volumes] | `Sharp.Obs`, `Sharp.volP`, `Sharp.hostSide`, `Sharp.hostVol`, `Sharp.logVol` | `Sharp/Volumes.lean` | definitions; same |
| (23.2) [sharp:reserve] | `Sharp.excessVar`, `Sharp.trialMassOf`, `Sharp.exposed_at_obsTime` | `Sharp/Volumes.lean` | definitions, and the exposed variance `M⁻¹` at the observation |
| (23.3) [sharp:times] | `Sharp.scaleK_bounds`, `Sharp.return_time_rows`, `Trans.trn_clock` | `Sharp/VolumeRows.lean`, `Sharp/ReturnTimes.lean`, `Trans/Scale.lean` | the comparisons as explicit inequalities, for every time up to `R·MD^{−.0001}` |
| (23.4) [re:data], (23.5) [sharp:mass], (23.6) [re:weighted] | `Native.SharpData` | `Native/Defs.lean` | definition; weaker in form and sufficient; see below |

### §24

| paper | Lean | file | relation |
|---|---|---|---|
| (24.1) [rg:ranges] | `Regrade.RgCentral`, `Regrade.RgTransition`, `Regrade.rg_consumer_holds` | `Regrade/Consumer.lean` | the two ranges, each with one statement that collects what §§25–34 use |
| §24.1 [rg:free] | `Regrade.rg_freeGap` | `Free/GapCentral.lean` | stronger: the window `\|E\| ≤ 𝔪^{−a}` for every `a > 0` |
| §§24.2–24.4 | `Regrade.rg_central_export`, `Regrade.rg_path_export` | `Regrade/CentralExport.lean`, `Regrade/PathExport.lean` | no separate statements; they are the versions of Propositions 8 [wa:prop] and 16 [tw:warm] with two bases |
| §24.5 [rg:sources] | `Stage.source_run`, `Regrade.rg_gram_host`, `Regrade.rg_installed` | `Source/Run.lean`, `Host/GramTransfer.lean`, `Host/Installed.lean` | split: the propagation of a source, the comparison of its Gram matrix with the host, the range and row sums |

### §25

| paper | Lean | file | relation |
|---|---|---|---|
| (25.1) [low:A:1], (25.2) [low:A:2] | `Sharp.cen_schedule_eventually`, `RLists.cen_lists` | `Sharp/Schedule.lean`, `WarmEnd/ListRows.lean` | equivalent, with explicit constants for `≍` |
| (25.3) [low:A:3] | `RLists.path_est`, `RLists.leg_keep`, `RLists.last_floor`, `Trans.ord_keep_end` | `Legs/PathEst.lean`, `Legs/Keep.lean`, `Legs/LastFloor.lean`, `Trans/OrdFailKeep.lean` | split: one leg, all legs, the last time, the incoming trace of a return; failure factor `1 + T_i`, with `T_i` the end time of the leg, for `1 + g`, with `g` its length |
| (25.4) [low:A:4], (25.7) [low:A:7] | `RLists.cen_loss_rows`, `Assign.list_loss` | `WarmEnd/ListRows.lean`, `HostWarm/Transfer.lean` | only the resulting loss of dimension, as inequalities between exponents |
| (25.5) [low:A:5] | `RLists.abs_row`, `RLists.abs_cut` | `WarmEnd/AbsCut.lean` | inside the proofs; the same bound is stated at (26.4), (26.5) |
| (25.6) [low:A:6] | `Assign.FxOK`, `Assign.average_cost` | `Assign/Defs.lean`, `Assign/Average.lean` | the first inequality of (27.7); the simplified right side is computed where it is used |
| (25.8) [low:A:8] | `RLists.leg_loss` | `Legs/Loss.lean` | same, for real spaces |
| (25.9) [low:A:9] | `RLists.last_entry`, `RLists.cen_last_rows` | `Legs/LastEntry.lean` | same bound; in the estimate behind it the coefficient of `1 + i'` is 35 for 32, and a pair fails with probability `2V^{−D}`, `D` arbitrary, for `e^{−cK}` |
| (25.10) [low:A:10] | `Inner.CenHost.NatDiag`, `RLists.diag_last`, `RLists.chain_cs`, `RLists.cen_diag_rows` | `Inner/Host.lean`, `ListTests/ChainRows.lean`, `WarmEnd/ListRows.lean` | split: the budget part, the increments, Cauchy–Schwarz on a chain |
| (25.11) [low:A:frames] | `RLists.frame_exists`, `RLists.last_frames` | `ListTests/Frames.lean` | same; one frame for each subset, then all subsets at once |
| §25.6 | `RLists.list_of_fail`, `RLists.list_of_fail_last`, `RLists.extraction_last` | `ListTests/OfFail.lean`, `ListTests/ExtractLast.lean` | same conclusions; another proof at the last time |

### §26

| paper | Lean | file | relation |
|---|---|---|---|
| (26.1) [low:B:1] | `RLists.WarmEnd`, `RLists.warmEnd_kept`, `RLists.term_run` | `WarmEnd/Defs.lean`, `ListTests/Geometry.lean`, `WarmEnd/TermRun.lean` | the bound as a definition; the last theorem produces it |
| (26.2) [low:B:2], (26.3) [low:B:3] | `RLists.EndState`, `Regrade.LateLines`, `RLists.end_inputs` | `WarmEnd/Defs.lean`, `Regrade/CentralExport.lean`, `WarmEnd/Inputs.lean` | equivalent; `𝒱` is bounded by `log²𝔪/√K`, one logarithm more |
| (26.4) [low:B:4] | `RLists.abs_row` | `WarmEnd/AbsCut.lean` | equivalent: the diagonal of `\|C\|`, from which the trace follows |
| (26.5) [low:B:5] | `RLists.abs_cut` | `WarmEnd/AbsCut.lean` | same; the number of lost directions, at most `C·BYk/Λ³`, is part of the conclusion |
| (26.6) [low:B:6] | `RLists.dir_rates` | `WarmEnd/Rates.lean` | equivalent up to one logarithm in the insertion |
| (26.7) [low:B:7], (26.8) [low:B:8] | `RLists.stage_dir` | `WarmEnd/StageDir.lean` | same, on one stage and for every past event |
| (26.9) [low:B:9], (26.10) [low:B:10] | `RLists.dir_join`, `RLists.join_rate`, `RLists.join_rec` | `WarmEnd/Join.lean` | split; the sum of the recurrence has the constant `4C₂` |

### §27

| paper | Lean | file | relation |
|---|---|---|---|
| (27.1) [low:C:1] | `Assign.position_moment`, `Assign.cost_moment`, `Assign.costs_out`, `Assign.CostMoment` | `Assign/Moment.lean`, `Assign/Defs.lean` | same; one statement for (27.1) and (28.2) |
| (27.2) [low:C:2] | `Assign.Residuals` | `Assign/Defs.lean` | same, where every cost is at most `a_cap K` |
| (27.3) [low:C:3] | `Assign.list_loss` | `HostWarm/Transfer.lean` | same, as an inequality between exponents |
| (27.4) [low:C:4] | `Assign.AuxEnd` | `Assign/Defs.lean` | the property of the auxiliary run, as a definition |
| (27.5) [low:C:5], (27.10) [low:C:10] | `Assign.resid_cell`, `Assign.price_central`, `Assign.price_free` | `HostWarm/ResidTools.lean`, `HostWarm/Resid.lean` | equivalent; the price of one unit of cost |
| (27.6) [low:C:6] | `Assign.install_block` | `HostWarm/Resid.lean` | same |
| (27.7) [low:C:7] | `Assign.FxOK`, `Assign.average_cost` | `Assign/Defs.lean`, `Assign/Average.lean` | the first inequality; the other two are arithmetic at the places of use |
| (27.8) [low:C:8] | `Assign.chg` | `Assign/Defs.lean` | definition; same |
| (27.9) [low:C:9] | `Assign.run_cg_mom`, `Assign.run_cg_out`, `Assign.epsM` | `Assign/RunMom.lean`, `Assign/Defs.lean` | same, with explicit constants |
| (27.11) [low:C:11] | `Growth.LowC11`, `Assign.host_lowC11` | `Growth/Schedule.lean`, `HostWarm/Low.lean` | same; the modulus is given by its positive square root |
| (27.12) [low:C:12] | `Assign.rank_of_price` | `HostWarm/Transfer.lean` | weaker constant: `3B_u + 4F` for `3B_u + 2F`, as in (28.11) |
| (27.13) [low:C:13] | `Assign.source_transfer` | `HostWarm/Pair.lean` | equivalent, with a fixed constant for the norm of the transferred source |
| §27.3 | `Assign.retry_exists`, `Assign.stage_bridge` | `Assign/Retry.lean`, `Assign/Bridge.lean` | equivalent, with a control of the law of the pair (result, displacement) that the paper does not write |

### §28

| paper | Lean | file | relation |
|---|---|---|---|
| Proposition 20 [low:M:warm] | `ShortPath.prop_short_paths`, `Assign.WarmStmt`, `Assign.WarmOut`, `Trans.warmPathsIn`, `Trans.hostPaths_of` | `ShortPath/Assembly.lean`, `HostWarm/Stmts.lean`, `Trans/HostPaths.lean` | equivalent or more general, with three weaker constants; see below |
| (28.1) [low:M:1] | `Sharp.pathH`, `Sharp.pathLen`, `Sharp.pathU`, `Sharp.termLen`, `Sharp.termU` | `Sharp/Schedule.lean` | definitions; same |
| (28.2) [low:M:2] | `Assign.position_moment`, `Assign.costs_out` | `Assign/Moment.lean` | with (27.1); `a_* = 1/16` |
| (28.3) [low:M:3] | `Trans.WarmPaths`, `Assign.WarmOut` | `Trans/Host.lean`, `HostWarm/Stmts.lean` | same, with a source of at least a fixed fraction of `k` directions |
| (28.4) [low:M:4] | `ShortPath.TrSetsTwo`, `ShortPath.sets_two`, `ShortPath.caps_sets` | `ShortPath/Restart.lean`, `ShortPath/Caps.lean` | same, on one run with both bases |
| (28.5) [low:M:5], (28.6) [low:M:6] | `ShortPath.path_rank`, `Sharp.rank_rows`, `ShortPath.rp_exponents` | `ShortPath/Rank.lean`, `Sharp/Exponents.lean`, `ShortPath/Assembly.lean` | equivalent, on one cell and with the ceiling `𝔪𝔟^{−.0105}`; exact installation up to `10𝔪^{.00014}` |
| (28.7) [low:M:7] | `ShortPath.short_loss`, `Assign.FxOK` | `ShortPath/Count.lean`, `Assign/Defs.lean` | same |
| (28.8) [low:M:8] | `Assign.chg` | `Assign/Defs.lean` | same definition as (27.8) |
| (28.9) [low:M:9] | none | – | an inequality between exponents, checked where it is used |
| (28.10) [low:M:10] | `Assign.host_lowC11` | `HostWarm/Low.lean` | with (27.11) |
| (28.11) [low:M:11] | `Assign.rank_of_price` | `HostWarm/Transfer.lean` | same |

### §29

| paper | Lean | file | relation |
|---|---|---|---|
| (29.1) [low:D:1], (29.9) [low:D:9] | `Forest.tree_cutoff` | `Forest/Cutoff.lean` | equivalent or stronger: the failure bound may be an integrated one, and `u` is any real number |
| (29.2) [low:D:2] | `Sharp.cen_forest_rows`, `Sharp.path_forest_rows` | `Sharp/ForestRows.lean` | same, one theorem for each schedule |
| (29.3) [low:D:3] | `RLists.ord_joint`, `Inner.inner_ordFail'` | `ListTests/OrdJoint.lean`, `Inner/OrdFail.lean` | same, with rate `τ/96000` on one leg and `τ/10⁶` along the run |
| (29.4) [low:D:4] | `Inner.inner_forest` | `Inner/Forest.lean` | part of the conclusion of the forest iteration, with explicit constants, outside a small probability |
| (29.6) [low:D:6] | `Inner.inner_prune`, `Inner.inner_prune_rows` | `Inner/Prune.lean` | part of the conclusion of the pruning |
| (29.5) [low:D:5] | `Forest.prune_iterate`, `Forest.sum_qU_le` | `Forest/Static.lean` | split into the two lines |
| (29.7) [low:D:7] | `Forest.parts_card_le` | `Forest/Levels.lean` | same |
| (29.8) [low:D:8] | `Forest.treeCost_le_levels`, `Forest.levelSum_le` | `Forest/Levels.lean` | split into the two lines |
| (29.10) [low:D:10] | `Forest.forest_union`, `Forest.forest_union_rpow` | `Forest/Cutoff.lean` | same, with explicit constants |

### §30

| paper | Lean | file | relation |
|---|---|---|---|
| (30.1) [low:E:1] | `Resp.resp_singular`, `Growth.LowE1Stmt`, `Growth.lowE1_of_resp` | `Resp/Sources.lean`, `Growth/Increment.lean`, `Growth/Growth.lean` | same bound; the failure power is chosen before `a'`, `b₀`, `R_*` |
| (30.2) [low:E:2] | `Resp.frame_gram` | `Resp/Frame.lean` | same |
| (30.3) [low:E:3], (30.4) [low:E:4] | `Resp.frame_gen` | `Resp/FrameGen.lean` | same, as exact identities at one point of the domain of the root |
| (30.5) [low:E:5], (30.12) [low:E:12] | `Resp.frame_rate` | `Resp/FrameRate.lean` | same, with explicit thresholds |
| (30.6) [low:E:6], (30.7) [low:E:7] | `Resp.frame_F_small`, `Resp.frame_logDet` | `Resp/FrameDet.lean` | same, for a prescribed frame, with failure probability `V^{−D}` |
| §30.1, the frame | `Resp.gauss_frame`, `Resp.frame_transfer` | `Resp/GaussFrame.lean` | same, with explicit constants |
| (30.8) [low:E:8] | `Resp.resp_sources'`, `Resp.resp_sources_chain'` | `Resp/Sources.lean` | same, for one or several clusters |
| (30.9) [low:E:9] | `Resp.fourth_init` | `Resp/Discard.lean` | equivalent: `y⁻¹` and the sup norm are replaced by their bounds through the entry logarithm |
| (30.10) [low:E:10] | `Resp.resp_charge`, `Resp.transferHyp_of_resp` | `Resp/Defs.lean` | weaker by one unit: `2Mn + 1` for `2d + o(1)`, with `M` clusters of at most `n` directions |
| (30.11) [low:E:11] | `Resp.ScaleOK` | `Resp/Defs.lean` | a hypothesis, as an explicit lower bound of `a²T` and an upper bound of the starting time |
| §30.3 | `Resp.resp_transfer`, `Resp.transfer_root_unif` | `Resp/Sources.lean`, `Resp/TransferUnif.lean` | the conclusions (10.9)–(10.12), with the small parameter `(2Mn + 1)/𝔪` |

### §31

| paper | Lean | file | relation |
|---|---|---|---|
| (31.1) [low:H:1], (31.2) [low:H:2], (31.3) [low:H:3] | `TwoGauss.twoGauss_frozen_sum` | `TwoGauss/Frozen.lean` | hypotheses of this theorem; each `o(·)` is a fixed `ε` |
| (31.4) [low:H:4] | `TwoGauss.twoGauss_frozen_sum`, `TwoGauss.twoGauss_frozen` | `TwoGauss/Frozen.lean` | equivalent; the second theorem has (31.8) as its hypothesis |
| (31.5) [low:H:5] | `TwoGauss.bordered_det_le` | `TwoGauss/Bordered.lean` | same |
| (31.6) [low:H:6] | `TwoGauss.chain_ratio_moment` | `TwoGauss/ChainMoment.lean` | same |
| (31.7) [low:H:7] | `TwoGauss.TruncGood`, `TwoGauss.truncation_good` | `TwoGauss/Truncation.lean` | weaker: some truncation `J` exists, and a cutoff of the coordinates is part of the event |
| (31.8) [low:H:8] | `TwoGauss.ExteriorBudget`, `TwoGauss.exteriorBudget_of_sumLog` | `TwoGauss/Bordered.lean` | definition, and its proof from the third line of (31.2) |

### §32

| paper | Lean | file | relation |
|---|---|---|---|
| (32.1) [growth:covers], (32.2) [growth:budgets] | `Growth.GrowthRegion` | `Growth/Schedule.lean` | definition of the two regions; the transition range has the extra condition `T_H D^{.03} ≤ p` |
| (32.3) [growth:required] | `Growth.growth_required`, `Growth.growth_required'` | `Growth/Growth.lean`, `Growth/Required.lean` | same bound; (30.1) is a premise, which `Growth.lowE1_of_resp` supplies |
| (32.4) [growth:jump] | `Growth.jumpLocal_of_transfer`, `Growth.jumpLocal_of_segGap`, `Trans.trn_jump` | `Growth/Jump.lean`, `Trans/SegGap.lean` | split: at an ordinary return, along a segment of fields, at a diagonal round |
| (32.5) [growth:noise] | `Growth.growth_noise` | `Growth/Noise.lean` | one grid step, with a product bound of the covariance |
| (32.6) [growth:local] | `Growth.growth_local` | `Growth/LocalEntries.lean` | same |
| (32.7) [growth:trace] | `Growth.growth_trace` | `Growth/SmoothTrace.lean` | same |
| (32.8) [growth:discard] | `Growth.increment_retained_split`, `Growth.increment_discard_propagate` | `Growth/IncrementAlg.lean`, `Growth/IncrementProp.lean` | split; the discarded directions are propagated with other rates; see below |
| (32.9) [growth:ratios] | `Growth.growth_sched` | `Growth/Schedule.lean` | same, for three schedules |
| (32.10) [growth:increments] | `Growth.growth_increments` | `Growth/Increment.lean` | same bound, other order of the constants |
| (32.11) [growth:initial] | `Growth.exterior_growth` | `Growth/Exterior.lean` | same, for a sequence of matrices |
| (32.12) [growth:final] | `Growth.growth_final`, `Growth.final_of_facts` | `Growth/Growth.lean` | same, outside probability `3V^{−D}` |
| (32.13) [growth:central], (32.14) [growth:transition] | `Growth.growth_budget` | `Growth/Growth.lean` | same, both regions in one theorem |

### §33

| paper | Lean | file | relation |
|---|---|---|---|
| (33.1) [low:I:1] | `Sharp.logVol`, `Inner.CenRange` | `Sharp/Volumes.lean`, `Inner/Scale.lean` | definitions; the bounds `K ≍ M/Λ`, `p ≤ CM/Λ` |
| (33.2) [low:I:2] | `Sharp.cenU` | `Sharp/Schedule.lean` | definition; same |
| (33.3) [low:I:3] | `Assign.costs_out` | `Assign/Moment.lean` | with (27.1) |
| (33.4) [low:I:4], (33.5) [inner:loss], (33.6) [inner:rank] | `Inner.ResidOK`, `Inner.inner_eligible` | `Inner/Host.lean`, `Inner/Eligible.lean` | same, for each supertile and for a light set of supertiles |
| (33.7) [low:I:5] | `Inner.inner_forestGood'` | `Inner/ForestGood.lean` | same |
| (33.8) [inner:terminal] | `Inner.aStar`, `Inner.inner_rows`, `Inner.inner_transfer_rows` | `Inner/Scale.lean`, `Inner/Rows.lean`, `Inner/LastTransfer.lean` | same, with the inequalities between exponents |
| (33.9) [inner:entry] | `Inner.CenHost.logZ`, `Inner.inner_entry'` | `Inner/Host.lean`, `Inner/LastEntries.lean` | same, with the constants of (25.9) |
| (33.10) [low:I:6] | `Inner.inner_exterior'` | `Inner/Candidates.lean` | same |
| (33.11) [low:I:7] | `Inner.inner_frames` | `Inner/LastFrames.lean` | same, for complex frames |
| (33.12) [low:I:8] | `Inner.CenHost.LastPass` | `Inner/Host.lean` | definition; also required of a component whose change is zero |
| (33.13) [low:I:9], (33.14) [low:I:10] | `Inner.inner_witness'` | `Inner/Witness.lean` | equivalent: the witness is normalized on the support |
| (33.15) [low:I:11] | `Inner.inner_twoHist'` | `Inner/TwoHistories.lean` | equivalent: for any two histories with the same warm data |
| (33.16) [low:I:12], (33.17) [low:I:13] | `Inner.inner_exact_eq`, `Inner.inner_exact` | `Inner/ExactEq.lean` | split: the identity and its norm bound |
| §33.6 | `Inner.inner_section`, `Inner.inner_lastTests'` | `Inner/Section.lean`, `Inner/LastTests.lean` | equivalent; see "Other routes" |
| (33.18) [low:I:14] | `Inner.inner_compareStmt'`, `Inner.inner_compare'` | `Inner/CompareLegs.lean`, `Inner/Compare.lean` | stronger: an arbitrary finite sequence of jump charges |
| §33.7 | `Inner.leg_exit`, `Inner.first_exitRun`, `Inner.inner_firstContact`, `Inner.inner_arrival`, `Inner.inner_core'`, `Inner.inner_restored'`, `Inner.inner_native` | `Inner/LegExit.lean`, `Inner/FirstContactExit.lean`, `Inner/FirstContact.lean`, `Inner/Prob.lean`, `Inner/LastTransfer.lean`, `Inner/Native.lean` | split; see "Proposition 19 in detail" |

### §34

| paper | Lean | file | relation |
|---|---|---|---|
| (34.1) [trn:prepared] | `Trans.trn_restored'`, `Trans.trn_core'` | `Trans/Restored.lean`, `Trans/Core.lean` | equivalent: at every history of a good event, with an arbitrary accuracy; the second theorem bounds the probability |
| (34.2) [trn:ordinary], (34.4) [trn:rounds] | `Trans.lvJ`, `Trans.lvT`, `Trans.lvU`, `Sharp.path_schedule_eventually` | `Trans/Scale.lean`, `Sharp/Schedule.lean` | definitions, and the properties of the schedule |
| (34.3) [trn:rank] | `Trans.trn_ranks'`, `Sharp.pathRank_eq` | `Trans/PathSpaces.lean`, `Sharp/Schedule.lean` | weaker: the rank of the sum of the residuals, not the sum of their ranks |
| (34.5) [trn:margins] | `Sharp.path_schedule_eventually`, `Sharp.path_rows` | `Sharp/Schedule.lean`, `Sharp/ScheduleRows.lean` | weaker: both bounds for `j`, only the lower bounds for `a_s²t_s` and `R_s^{test}/k_*` |
| (34.6) [trn:path] | `Trans.trn_path` | `Trans/PathOfFail.lean` | equivalent: modulus at least `20^{−k}`; the comparison with `e^{−εT}` is made where it is used |
| (34.7) [trn:joint] | `Trans.trn_ordFail'`, `Trans.trn_ordFloors'` | `Trans/OrdFail.lean` | stronger: no cutoff of the increments in the event; rate `d₁τ/100` |
| (34.8) [trn:prefix], (34.9) [trn:unmarked], (34.10) [trn:covers], (34.11) [trn:prev] | `Trans.trn_prefix'` | `Trans/Prefix.lean` | same, outside probability `V^{−61}` |
| (34.12) [trn:timing] | none | – | two inequalities between exponents, checked where they are used |
| (34.13) [trn:logs] | `Trans.TrnHost.Ent`, `Trans.logT`, `Trans.trn_entries'` | `Trans/Host.lean`, `Trans/Scale.lean`, `Trans/LegEntries.lean` | same |
| (34.14) [trn:source] | `Trans.TrnHost.RespS`, `Trans.trn_response'` | `Trans/Host.lean`, `Trans/Response.lean` | weaker and sufficient: the exponent `b'_sT` for `10b'_sT` |
| (34.15) [trn:section] | `Trans.trnK0`, `Trans.trn_tests'` | `Trans/Scale.lean`, `Trans/DiagTests.lean` | weaker and sufficient: the bound summed over components, sites and types, `V^{−61}` for each round, without conditioning |
| (34.16) [trn:gram] | `Trans.trn_floors'` | `Trans/PathFloor.lean` | equivalent: the floor `exp(−R_s/(H₃Λ))` on at least `¾d₁k_*` directions |
| §34.4, §34.5 | `Trans.trn_candOK'`, `Trans.trn_exterior'`, `Trans.trn_twoHist'`, `Trans.trn_witness'`, `Trans.trn_native_id'`, `Trans.trn_firstContact`, `Trans.trn_roundContact`, `Trans.trn_arrive'` | `Trans/Exterior.lean`, `Trans/TwoHistories.lean`, `Trans/FailWitness.lean`, `Trans/Run.lean`, `Trans/OrdRun.lean`, `Trans/Rounds.lean` | split |

## Statement differences

### §17, the host

**Lemma 13 [as:entrance]** is `Host.entrance`. The paper assumes the bounds "for all fixed orders required in the proof" and `‖ν − m/Y‖_∞ + ‖Q‖ = o(1)`. The Lean theorem names everything:
- the orders are finite sets `𝔅`, `𝔙`; the primary squares need the additional orders 0, 60 and `v = 3`;
- the primary squares have side `6N_tile`, the exponent of the tile side satisfies `B₀ > 4000`, and there are at least four tiles on each axis;
- `o(1)` is a pair: for each `ε ≤ 1/2` there is `δ` such that primary roots within `δ` give a host root within `ε`;
- the host constants come before `B₀`, as the last sentence of the lemma demands;
- the primary form bound is on some grid with cells of side between `ℓ/3` and `ℓ`, the host form bound on every such grid.

The premises are supplied by `Stage.producer_of_prop` (`Stage/Producer.lean`) from Proposition 8 [wa:prop] and by `PathWarm.tw_entrance` (`PathWarm/TwEntrance.lean`) from Proposition 16 [tw:warm].

**(17.7) [as:clip]** (`Host.clip` on one torus, `Host.host_clip` on the host) is stated for grids whose cells are numbered in cyclic order along each axis. The paper's grids have this property by construction; in Lean the distance of two cells is read from their numbers, so it is a hypothesis.

Other differences in §17 are explicit constants and the invertibility of the pencil `ℋ − β[ν]`, which is a conclusion in Lean.

### §18, the tests at an ordinary return

**Lemma 14 [re:joint].** `Return.joint_failure'` has the rate `b₁ = d₁τ/12` and the explicit conditions `ε ≤ τ/200`, `α ≤ τ/10⁵`, `rank Δ ≤ d₁k/72`, `T` and `k` large. The failure events are arbitrary measurable sets on which a witness exists. The common event `𝒢_l` enters through its properties: the size bounds, the cutoff of the increments, the protection of each prescribed pair. Different neighbourhoods are at distance at least `e^{10T}/2`. `Trans.ord_joint_block` removes the cutoff from the event: a block on which the increment is large has probability `e^{−K³/5}`, and this takes the place of its failure. So the term `2V_*e^{−K³/2}` of the paper does not appear in the joint failure bounds of §§33.4 and 34.2. `Return.joint_run_good` (`Return/JointRun.lean`) supplies the common event along the run.

**(18.5) [re:protected].** Only the first inequality is stated. The paper remarks that only this one enters the probability bound.

**The uniform estimates of §18.2 [re:uniform].** `Unif.unif_estimates` proves (10.7)–(10.12) at the returns for each component, on the space `ran Δ + ℂe_x`. At a return without components this gives no bound (10.8) on `ℂe_x`, and `Unif.unif_estimates_retGood` adds it. Both theorems give one sufficiently large order; `Inner.runUnif_retGood_all'` holds for every large order `m'`, with the low ceilings fixed first, which is the order of choices in the paper. The start is a state with `1 ≤ y_m ≤ Im m` in place of `Im(m/Y) = 1`; the applications have equality. At the incoming trace of a return the paper stops inside the guard by continuity. On the grid the state at the incoming trace must itself be in the guard, and a separate one-step estimate carries (10.7) and (10.8) with a factor 2.

**(18.9) [re:diagonal].** The paper says that each site is counted at most seven times. This needs `h ≥ 1`, which is a hypothesis of `Unif.diagonal_sq`; at `h = 0` the step `(0, 0)` is allowed. The paper's `h` is large.

### §19, the first proposal for the short paths

**Proposition 15 [ts:clean]** is `PathWarm.ts_clean`: the free root has (19.2) and the first two bounds of (19.3) at every trial size, and the other bounds of (19.3) at the original variance, as in the paper; and the first proposal succeeds with probability at least `1 − 𝔪^{−D}`. The energy window has half the lower end of (19.1), which is the extension that §24 needs. The successful event contains (19.4), (19.5), the smoothing bounds, the primitive tests, and the first line of (14.3). It does not contain the bounds (13.40) [cl:cells] and the second bound of (13.15) [cl:inj]; these follow from (19.4) and are the deterministic theorem `PathWarm.ts_cells` (`PathWarm/TsCells.lean`) and its companions. The stop has fixed margins (`1/8`, and an eighth of the gap constant) in place of the asymptotic ones. `PathWarm.ts_spatial` gives the first line of (14.3) at every time up to `s₀`, not only at `s₀`.

### §§20–22, Propositions 16–18

**Proposition 16 [tw:warm]** is `PathWarm.tw_warm`. The caps, the bounds (20.2) and the terminal bounds are as in the paper, for every admissible family of corrections. Four points differ.
- The side of the square satisfies `l ≥ 𝔪^{32}`; the paper has `M^{31} = o(n)`. The squares of the construction are much larger.
- The success of the start is an unconditional event of probability at least `1 − 𝔪^{−D}`. The bound `M^{−.4}` of the increments on the first stage is part of it, since a test may not look ahead.
- The constants `C_{m'}`, `C'_{v'}` of the terminal bounds may depend on the exponent `A` in `𝔪 ≤ 𝔟^A`. This exponent is absolute in all uses, so the independence of `B₀` and `D_*` is kept.
- The last sentence of the proposition, that Proposition 9 and Lemma 10 [co:source] apply at every join, is not repeated. The bounds they need are among the conclusions.

`Regrade.rg_path_export` adds two bounds that the paper takes from the proof: `‖C‖_mix ≤ C_x` from time `51 log 𝔪` on, and polynomial bounds of `G⁻¹` and `β⁻¹`.

**Proposition 17 [tr:rank]** has a deterministic and a stochastic half. `PathWarm.tr_rank_det'` gives both inequalities of (21.1) at a state with (21.2) and the ordinary bounds, for a metric built from at most `n₀` copies and for `𝒜 ≤ 𝔪^{.9905}`. `PathWarm.tr_sets_red` proves `PathWarm.TrSetsStmtP` from the statement of Proposition 16, which `PathWarm.tw_warm` proves: with rejection at most `2𝔪^{−D}` at the start and on each stage, (21.2) holds at every reached join. The paper uses "exactly the correction of Proposition 9"; in Lean the correction may be any one that (15.1) [co:metric] allows, so the statement is stronger. The drift inequality (21.8) is stated in integrated form along a stage.

**Proposition 18 [tp:path]** is `PathWarm.tp_path`, for `k ≤ 𝔪^{.99}`. The start fails with probability at most `1/2`, unconditionally, and each stage is rejected with conditional probability at most `1/2`; the paper says that every conditional probability of success exceeds `1/2`. The conclusion is the source space of dimension `d_path·k`, without a repetition of (14.2) [wa:ordinary]; where both are needed, `PathWarm.path_prop_closed` gives them on one run. The proof of the paper treats the free Gram matrix for `k ≤ M`, and `PathWarm.path_gram` does so for `k ≤ 𝔪`; no Lean theorem states the whole proposition in this larger range, and the paper does not claim it.

### §23, the data at the last return

**(23.4)–(23.6)** form one definition, `Native.SharpData`. Item by item:
- the gap `‖Q‖ ≤ q_gap` and `J₀, J₆₀ ≤ C` are as in the paper;
- the logarithmic bound reads `|ν_x| + 1/y_x ≤ e^C e^{Cj}`;
- the two-sided mass bound of (23.4) is not written. It follows from the empirical error, because `Im m ≥ 1` and the error is at most a small `ε` on every square of side at least `ρ₀ℓ_j`;
- (23.5) has an arbitrary `ε` on the right side, with `b` chosen after `ε`. The paper has `o(1) + C_*(√(p/K) + p/K)`, which is `O(√b) + o(1)`; the explicit rate is not used later;
- (23.6) is as in the paper.

**(23.3) [sharp:times].** The theorems on the scales hold for every time up to `R·MD^{−.0001}` and every `R`, so they cover both choices of `j`.

### §24, the change of base

§24 has no numbered result besides (24.1). Its content is the pair of definitions `Regrade.RgCentral`, `Regrade.RgTransition` and the theorem `Regrade.rg_consumer_holds`, whose only hypotheses are `0 < κ < 4` and `0 < C_c`, with `C_c` a constant of the transition range. The warm evolution ends at `60 log 𝔪`, the side is at least `M^{32}`, and `0 ≤ η_f ≤ M⁻¹` replaces the two values of (23.2). The free gap estimate (`Regrade.rg_freeGap`) holds for windows `|E| ≤ 𝔪^{−a}` with any `a > 0`; the constants depend on `a`. The comparison of the Gram matrix with the host has the error `e^{−Z⁴}`, `Z = M^{100}`, on at most `M` sites near a tile.

### §§25–26, the lists

Weaker constants, all sufficient:
- The entry estimate from which (25.9) [low:A:9] follows has the coefficient 35, not 32 (TeX 11227), and fails for a given pair with probability at most `2V^{−D}`, `D` arbitrary, not `e^{−cK}`. The coefficient is multiplied by a time that is small compared with `T`, and the union is over polynomially many pairs.
- (25.3) [low:A:3] fails on a leg with probability at most `C(1 + T_i)e^{Ck − cK}`, where the paper has the length `g` of the leg for its end time `T_i`; the factor is absorbed by `e^{−cK}`.
- The rows for the last frames contain the main loss `MD^{−.00022}Λ` only; the term `Λ log Z₀` is added where the frames are used.
- In (26.2), (26.6) and (26.9) the insertion is bounded by `log²𝔪/√K` and the error of a correction by a small power `𝔟^{−b_s}`. In (26.10) the sum of the series has the constant `4C₂`, and the remark that the start bound is mapped strictly into itself is not stated.
- In the preparatory estimates of §10 that §§25, 26 read, the drift (10.6) has `H/16` for `H/32`, and the middle term of (10.4) is not stated.

The number of steps of a list is a whole number at most `H log 𝔪`, and the bounds (26.1)–(26.8) hold at the nodes of the time grid. The warm interval ends at `60 log 𝔪`.

### §§27–28, the assignment

**Proposition 20 [low:M:warm]** is `ShortPath.prop_short_paths`, a theorem for `0 < κ < 4` and any number `Mo ≥ 60` of moments. It asserts the property `Assign.WarmStmt` for the short paths; `Assign.WarmOut` is the list of conclusions.
- The family of paths is an arbitrary finite family of short paths near the tiles; the paths of length `k_l` and `k_*` are one instance (`Trans.hostPaths_of`).
- The conclusions hold with probability one, and the budget `max_A B_A ≤ a_cap K` is a separate event. Where the budget fails, the cost is zero and the reference is the native matrix, so that no statement is empty there.
- (28.2) and the probability of the budget event are part of the output of the assignment (`Assign.costs_out`); `a_* = 1/16`.
- The price `D^{−.00018}` holds up to a cost of `(M/2)D^{−.0105}`, half the paper's ceiling. The price `D^{.000016}` has no ceiling. Exact installation is required up to a cost of `4H_act`, where the paper has `10H_act`; no larger cost occurs in the uses.
- The source has dimension at least `d₁k − 2D^{−.00018}(3B_u + 4F)`, with `F` the logarithmic term of (28.7). This is (28.11) [low:M:11], counted twice for the passage to the kernel, and it leaves a fixed fraction of `k` for eligible paths.
- Under a partial restoration the range is at most `M^{100}` and the row sums at most `2M^{100}`. The power enters only through a free exponent. These two bounds are also all that is stated about the matrix at the end of the primary run.
- `B_u` near a path is the cost of the unmarked supertiles at grid distance at most one from the supertile of its root, and in §34 from any of its sites. The latter is slightly stricter, and it is only used near light components.
- `Trans.warmPathsIn` gives the constants before the number of moments, which §34 needs.

**The warm host of §27** is a separate theorem of the same form, for the lists in the central range: `Assign.prop19'` and `Assign.host_lists'` (`HostWarm/Pot.lean`), from `Assign.warm_out'`. In spite of the first name and of comments in `HostWarm/Stmts.lean` and `HostWarm/Assembly.lean`, this is not Proposition 19 [prop:sharp] but a step of its proof. An eligible list keeps `(1 − 1/300)k` directions before the loss, where the paper writes `k − o(k)`; the later sections allow a larger loss.

**Other points of §§27–28.** In (27.12) [low:C:12] the bound is `3B_u + 4F`, where the paper has `3B_u + 2F`; the two rules of assignment share one theorem. In (27.13) [low:C:13] the transferred source has a fixed constant in place of a factor `1 + o(1)`; it is chosen before `M`. In §§27.5–27.6 a factor `1 + o(1)` is a fixed factor (64), and it is used a bounded number of times. For the native diagonal, (25.10) [low:A:10] is stated with the bound `n_j/10⁶` for a chain of `n_j` steps, and its hypothesis counts the cost of all supertiles at distance at most one, marked or not; for the light components that are tested the two counts agree. The assigned potential is bounded in total by `(1 + N)𝔪^{−.4}`, with `N` the number of stages, and not cell by cell.

### §29, the surviving components

The same iteration serves §§33 and 34, as one theorem `Inner.inner_forest` (`Inner/Forest.lean`) and one pruning theorem `Inner.inner_prune`. The good events of the levels are an arbitrary decreasing sequence. The ratio `U_j ≤ μT_jk_j` is required only at levels where `U_j` exceeds the activation cost, the only ones that occur. The geometric step is the premise `Inner.GeoOn`, which is proved on the evolution. `Forest.tree_cutoff` takes the bound of the joint failures in integrated form, so a cutoff that depends on the warm data is allowed.

### §§30–32, response, two perturbations, exterior products

**Order of the constants.** In (30.1) [low:E:1], (32.3) [growth:required], (32.10) and (32.12) the failure power `D` (for (32.3), the powers and `C_F`) is chosen before `a'`, `b₀` and `R_*`. The paper chooses it last. Nothing is lost, because the powers that §§33 and 34 request depend only on the tree cutoff.

**(30.10) [low:E:10].** The trace norm is at most `2Mn + 1`, where the paper has `2d + o(1)`. In the transfer of §30.3 the small parameter is therefore `(2Mn + 1)/𝔪`. Both sums of charges in §§33 and 34 are computed with it.

**(31.4) [low:H:4].** The paper's `o(R)` are bounds `εR` with one absolute `ε > 0`, chosen before `R` and `k`. The hypotheses `B*B = Im C > 0` and `|log σ| = o(R)` are dropped: the first is not needed, the second follows from the others.

**(31.7) [low:H:7]** is the property `TwoGauss.TruncGood`: some truncation `J` of the inverse exists for which `JL` is an orthogonal projection with kernel of dimension less than `k/300`, and the coordinates of the perturbation are bounded. The proof of (31.4) uses this and no more.

**(32.4) [growth:jump].** `Growth.jumpLocal_of_segGap` assumes that `‖βG∘G‖ ≤ 9/16` along the whole segment between the two fields, where the paper takes the average over the segment, and entry logarithms at most `T/8`. `Trans.trn_jump` proves this premise at a diagonal round; at an ordinary return the transfer theorem gives the conclusion directly.

**(32.7)–(32.10).** The constants are explicit; in the propagation of the discarded directions after (32.8) the proof has the rates `0.7` and `1.4`, where the paper has `1/2` and `1`. In the transition range `Growth.GrowthRegion` contains the condition `T_H D^{.03} ≤ p`, which holds in §34.

### §33, the central range

- **Zero changes.** A tested component whose change is zero is tested as well, and it may fail; it is then kept with zero residual. (33.12) is asked of every last component.
- **The scale.** Only the upper bound of `p/K` is recorded in the statements on the evolution. The start of the clock lies in `[59Λ, 61Λ]`; the paper has `60Λ − log Y`.
- **The joint failure of `z` components, §33.4 [inner:forest]** (`Inner.inner_ordFail'`), has the rate `τ/10⁶` and no cutoff in the event; it is a conditional bound given the history at `T_{j−1}`.
- **(33.13) [low:I:9].** The witness is normalized on the support of the component. The bound at the extra site is larger by one unit.
- **(33.15) [low:I:11]** compares any two histories with the same warm data whose native potentials at `T` differ only on `F ∪ {x}`. The remote part of the difference is asserted to exist with an explicit bound.
- **(33.18) [low:I:14].** `Inner.inner_compareStmt'` allows an arbitrary finite sequence of jump charges with a small sum. The first level constant `C₁` may be chosen before the accuracy. At each return only the empirical error and `‖Q‖ ≤ 3/32` are asserted; the two-sided masses and the form bounds are derived from them where they are read.
- **Constants.** The exceptional probabilities are written as fixed powers `V^{−61}`, `V^{−75}` and so on, smaller ones being available in the proofs.

### §34, the short paths

- **(34.3) [trn:rank]** bounds the rank of the sum of the residuals of a component. The paper bounds the sum of the ranks; only the rank of the sum enters the tests, and the size of the support is bounded separately.
- **(34.6) [trn:path]** gives a path in the neighbourhood of radius `2k` of the support with modulus at least `20^{−k}`. At a diagonal round `Trans.trn_witness'` gives a path inside the patch with modulus at least `2e^{−R_s}`, which is what (34.15) uses.
- **(34.14) [trn:source].** The singular values are at most `e^{−b'_sT}`; the paper has `e^{−10b'_sT}`. The transfer theorem uses the former. The charge of a round is `(2m d_s + 1)/K` with `m` the number of parts.
- **(34.8)–(34.11) [trn:prefix]** are asserted at histories where the earlier rounds have passed, outside probability `V^{−61}`.
- **(34.15) [trn:section].** The paper bounds, for one component, one site and one failure type, the probability conditional on the history at `i_w` by `e^{−c_*k₀R}`. `Trans.trn_tests'` bounds, for each round, the unconditional probability that the round is reached with the pre-test estimates and some test fails, by `V^{−61}`; the rate `e^{−c_*k₀R}` is not in its statement. This is the sum over components, sites and types that the paper takes at the end of the same subsection.
- **(34.16) [trn:gram].** The total loss `o(R_s/Λ)` is `R_s/(H₃Λ)` with `H₃` a large constant, and the dimension is at least `¾d₁k_*`.
- **(34.1) [trn:prepared]** is a statement at each history of a good event, with error an arbitrary `e` in place of `o(1)`; `Trans.trn_core'` bounds the probability of the complement by `V^{−60}`.
- After a failed round the construction goes on formally. Up to the first failure it agrees with the paper's, and only this part is used.

## Proposition 19 in detail

**The two theorems.** Proposition 19 [prop:sharp] is
- `sharp_entry` (`Statement/Main.lean`), hypotheses `0 < κ < 4`, with the conclusion `Native.SharpEntryHyp κ` (`Native/Defs.lean`): the transmission row of (23.1);
- `sharp_spectral` (`Statement/Main.lean`), hypotheses `0 < κ < 4` and `0 < a`, with the conclusion `SharpSpectralHyp κ a` (`Sharp/SpectralEntry.lean`): the spectral row.

The names of the two conclusions end in `Hyp` because other theorems have them as hypotheses: `bulkTheorem_of_sharp` (`Statement/Final.lean`), `fractional_of_sharp` (`Statement/Fractional.lean`), `Native.ctNativeOut_of_sharp` (`Native/NativeOut.lean`), `spectralObs_of_sharp` (`Sharp/SpectralObs.lean`) and `rowTarget_of_spectral` (`Count/RowPhysical.lean`).

**What they say.** There are constants `c_κ ≤ C_κ` and the constants of (23.4). For every order `m'` above a threshold there is a constant `C_{m'}`; then, for every accuracy `ε` and every `R`, and for all large `M` and every energy of the range, there are
- a height `Y` with `c_κ ≤ Y` and `c_κ h ≤ Y ≤ C_κ h`, with `h = h(u)`;
- a deterministic time `j` with `RΛ ≤ j ≤ C_κ MD^{−.0001}`;
- a profile `m`, a grid of cells and a measurable set `S` of potentials on the square of side `L_*`, such that `Native.SharpData` holds at every potential of `S`.

The complement of `S` has probability at most `V_*^{−60}` when the potential has independent centred Gaussian values of variance `(1 − e^{−j}/Y)/𝔪`, which is the law of the native potential at time `j`.

**Differences from the paper's statement.**

| point | paper | Lean | why it suffices |
|---|---|---|---|
| probability space | an event on an enlargement of the Gaussian history | a measurable set of native potentials at `j` | the enlarged event is projected to the native potential by `Inner.inner_native` (`Inner/Native.lean`); all conclusions depend on this potential only |
| reference matrix | `H^{ref}_{j+} = H⁰_j` | the data are stated for `H⁰_j` | the identity is proved on the evolution (`Inner.inner_restored'`, `Trans.trn_restored'`) and used to pass to `H⁰_j` |
| later increments | independent of the history | not stated | the native law is a product of Gaussians, so the applications add an independent increment |
| time `j` | `MD^{−.0001}` in the central range, of order `MD^{−.01}` in the other | the bounds `RΛ ≤ j ≤ C_κ MD^{−.0001}` | the applications use only `Λ ≪ j = o(P/Λ)` |
| `K ≍ K_E` | stated | follows from `c_κ h ≤ Y ≤ C_κ h` | `K = 𝔪/Y` (`Sharp.scaleK_bounds`) |
| window centre | any `E` with `\|u − E\| ≤ 2(a + 1)/K_E` | `E ∈ I_κ` in the spectral row | the spectral statements of the paper have the centre of the window in `I_κ` |
| error (23.5) | `o(1) + C_*(√(p/K) + p/K)` | an arbitrary `ε`; the coefficient `b` is at most some `b₁(ε)` | `p/K = O(b)`; see §23 above |

In the spectral row the order is therefore: the data constants, `m'`, `C_{m'}`, `ε`, `b`, `R`, `M`. This is the paper's rule that `b` comes last. In the transmission row there is no `b`, and `ε` and `R` come together before `M`.

**The two observations.** `Sharp.Obs` (`Sharp/Volumes.lean`) has two cases: `spectral b E`, with `P = bK_E` and `η_f = V_*^{−3/4}`, and `transmission`, with `P = MD^{−.00005}` and `η_f = e^{−128P}`. The side `L_* = P_*⌈M⁴e^{64P}/P_*⌉`, the volume, `p`, `η_f` and `𝔪` are functions of the observation (`Sharp.hostSide`, `Sharp.hostVol`, `Sharp.logVol`, `Sharp.excessVar`, `Sharp.trialMassOf`). In the spectral case the side depends on the centre `E`, and the test energy `u` is a separate variable. All of §§33 and 34 is proved for both cases at once.

**The two ranges of the energy.** They are `Inner.CenEnergy M u`, that is `|u| ≤ 3D^{−.003}` (`Inner/Scale.lean`), and `Trans.TrnEnergy κ M u`, that is `½D^{−.003} ≤ |u| ≤ 4 − κ/2` (`Trans/Scale.lean`). They overlap, and `Trans.cen_or_trn` shows that they cover `I_{κ/2}`. §33 gives the two conclusions in the first range (`Inner.inner_output_entry'`, `Inner.inner_output_spectral'`, `Inner/Output.lean`), §34 in the second (`Trans.trn_output_entry'`, `Trans.trn_output_spectral'`, `Trans/Output.lean`). Each range has its own constants. `Trans.sharp_of_ranges` and `Trans.sharp_of_ranges_spectral` (`Trans/Join.lean`) take the smaller lower and the larger upper constants; the data are monotone in all constants (`Native.SharpData`, `Trans.sharpData_mono`). In the overlap one of the two constructions is chosen, as the paper allows.

**The constants of the output.** In (23.4) the paper writes the constants of the incoming warm data and those at the last return with the same letters. In Lean the two sets are separate. If `c` is the ceiling chosen for the start of the ordinary legs (see below), the output has
- the gap `q_gap = 1/4`;
- the constant `c` in the logarithmic bound and for `J₀, J₆₀`;
- the lower constant `1/c` and the upper constant `c` in the comparison of the forms.

The constants of the profile, of the smallest square (`ρ₀`) and of the grid are those of the warm data. All of them are chosen before `m'`, before the accuracy and before `M`. The paper requires the same when it says that the low data are uniform in the accuracy.

**The order of the low constants.** §33.7 fixes the terminal ceilings first, then the source bounds, then the ceilings at the next start. In Lean the order is written once, in `Inner.InLow` (`Inner/LowOrder.lean`), and each statement about the evolution uses it (`Inner.ForHosts'`, `Trans.ForTrn'`):
1. `κ`, `a` and the constants of the warm host;
2. `K_t`, the ceiling of `J₀, J₆₀, J₁₂₀` on the last part of every leg;
3. the ceiling of the source bounds through order 30;
4. the ceiling `c ≥ 2K_t` of the low data at the start of every leg;
5. the constant of the envelope of the entries;
6. the constants of §33 in the order `Inner.InOrder` (`Inner/Order.lean`): the order `m'` of the run; the ceiling of its source bounds; `τ`; `α_ret`; the ceiling of the operator and weight constants; the ceiling of the high source bounds at the last time; `C₁`; the exponent of (33.3); `R_*`; the two coefficients of (33.8) [inner:terminal]; the ceiling after the last restoration;
7. the accuracy, then the volume coefficient, the mesh, the size of the grid, and `M`.

A constant may depend on all earlier ones. The hosts of §§27 and 28 exist in this order: `Inner.host_stmt_holds` (`Inner/HostAdapter.lean`), for every `a`, and `Trans.trn_host_stmt_holds` (`Trans/HostAdapter.lean`), for `0 < κ < 4`.

**First contact.** The paper stops the evolution at the first contact with the boundary of a region of good states, and closes the argument in §33.7 by improving each bound (TeX 15160–15193). In continuous time the state at the stop is on the boundary. On a time grid the state after the last good node can be beyond it, so the improvement must hold at every node, with room. The Lean argument is as follows.
- The guard of a leg contains the bound `‖Q‖ ≤ 1/8`, a ceiling `c` of `J₀` and of the moment of order 40, a ceiling `K_t` of the cell masses, the amplitude of the operator bound and the cap of the field. Except for the gap, the ceilings are the constants of steps 2, 4 and 6 above.
- `Inner.innerGuard` (`Inner/GuardMargin.lean`) is the same region with a strict margin in every condition: three quarters of the gap, half of the ceilings, one half less in the amplitude.
- The start is in the smaller region (`Inner.entrance_innerGuard`, `Inner.inner_start`, `Trans.trn_start`, `Inner/GuardStart.lean`).
- `Inner.leg_exit` (`Inner/LegExit.lean`): given the history at the start of a leg, and as long as the comparisons of §33.7 hold, all nodes of the leg are in the smaller region, outside conditional probability `2V^{−D}`. The comparisons of the gap and of the masses are also used at the first node beyond the guard, which excludes a jump over the boundary.
- `Inner.inner_firstContact` (`Inner/FirstContact.lean`): outside probability `V^{−75}`, every node from the start to `T` is in the smaller region, on every leg from its first to its last node, both included. The last node of a leg and the first node of the next are the two sides of a return.
- `Inner.inner_arrival` (`Inner/FirstContact.lean`): outside probability `V^{−60}`, every return is reached, with its estimates and with the low source ceilings.

For §34 the same is done up to `T_H` (`Trans.trn_firstContact`, `Trans/OrdRun.lean`), and then from round to round (`Trans.trn_roundContact`, `Trans.trn_arrive'`, `Trans/Rounds.lean`), since each round needs that the tests of the earlier rounds have passed.

## Other routes

Places where the Lean proof does not follow the proof of the paper.

- **Finite time grid** (all of §§18–34). Itô's formula is replaced by one-step estimates with frozen coefficients, a Taylor expansion on the domain of the root and an explicit remainder; martingale bounds by exponential supermartingales on the grid. Where the paper uses that a process stops exactly at a level, the Lean statement has a margin.
- **(17.3) [as:form], upper bound.** The tail is estimated with `J₆₀` and the mass of balls, not with an eighth moment of the displacement. On the primary squares, where the bound is an input of Lemma 13, it comes from the comparison with the free form in Fourier space, and its constants depend on the constants of the free symbol only.
- **(17.3), lower bound.** By weighted medians, with a tail level `α` that is fixed before the radius of the clip.
- **The host root of §17.2.** A contraction on explicit balls, with explicit Lipschitz bounds from the resolvent identity.
- **(17.7) [as:clip].** On one torus the far pairs are controlled by the upper bound of (17.3) for the truncated function. On the host the function is transported to one primary square, and the clip is applied there.
- **§18.2, the comparison across returns.** The completed jumps are subtracted from the field, and one comparison is made on the whole prefix, in the form of a tracked process on the legs. The estimates are proved leg by leg and joined by a union over the legs.
- **(21.8) [tr:drift]** is used in integrated form, so no comparison theorem for differential inequalities is needed.
- **§25.6, the list at the last time.** Since `log Z₀` may exceed the number of steps, the Lean proof works on `ℤ²` in a box around the root and counts the sites of a chain with multiplicity.
- **§27.3, the retry.** The nearest acceptable draw is given as a measurable function of the draw and the past; the theorem contains the exponential moment of the displacement and a bound of the joint law of result and displacement.
- **§§27.1 and 28.1.** The exponential moments (27.1) and (28.2) are one theorem with two activation levels.
- **§29.1, the selection of components.** A static rule on the supertiles, and generating edges in place of a spanning tree.
- **§§29.5, 33.4 and 34.2.** One forest iteration and one pruning for both ranges, in place of two arguments with stopping times.
- **§§30.2 and 32.4, retained directions.** The projection on the spectral subspace above a threshold replaces an ordered basis of eigenvectors, which is not a measurable choice at a crossing of eigenvalues.
- **(31.7) [low:H:7].** The rank bound is proved directly from a lower bound of the determinant, not by contradiction.
- **(32.11) [growth:initial].** The initial bound uses a shift of singular values under a perturbation of finite rank.
- **§33.6, the last tests.** The paper freezes a section of the history. The Lean proof compares two histories with the same warm data; the two free increments of the first leg are exchanged by a measure-preserving map, and the failure set is enlarged to a set that is measurable in all variables. `Inner.inner_section` (`Inner/Section.lean`) then applies (31.4) to each section. §34.4 uses the same theorem.

## Results of the paper with no Lean statement

All eight numbered results of §§17–34 have Lean statements. The following formulas have none.

| paper | what is used instead |
|---|---|
| (19.6) [ts:convert], the change of units | the definitions in rescaled variables; only `J(0)` has a name, `PathWarm.freeJ0` |
| (19.8) [ts:flat] | nothing: it explains why the window (19.1) stays away from zero energy |
| (22.1) [tp:chart] | a step inside the proof of `PathWarm.path_gram` |
| (25.4) [low:A:4], (25.7) [low:A:7] | the final inequality for the loss of dimension (`Assign.list_loss`, `RLists.cen_loss_rows`) |
| (25.6) [low:A:6] | the first inequality of (27.7) and arithmetic at the place of use |
| (28.9) [low:M:9], (34.12) [trn:timing] | inequalities between powers of `D`, proved inside the theorems that need them |
| the second half of (18.5) [re:protected] | not needed |
| the second and third inequality of (27.7) [low:C:7] | arithmetic at the place of use |
| the last sentence of Proposition 16 [tw:warm] | the hypotheses of Proposition 9 and Lemma 10 are checked where these are applied |

The subsections of §24 are not stated one by one; `Regrade.rg_consumer_holds` contains what later sections read.

## Remarks on the text of the paper

These points do not affect any result; the Lean statements have the form given here.

- TeX 8579, after (18.9) [re:diagonal]: "each site is counted at most seven times" needs `h ≥ 1`.
- TeX 8970, §19.1: the uniqueness of the positive root on the regular part follows from the Cauchy–Schwarz argument in the proof of Lemma 2 [fr:root]; the sections cited there give uniqueness only near the boundary value.
- TeX 8992, §19.1: the bound of the remaining spatial gap needs the step `|ξ|/η ≥ M^{1/4}/Y → ∞` for `|ξ| ≥ M^{−3/4}` and `Y ≍ 1`.
- TeX 9073, §19.1: the Lean proof (`PathWarm.zero_gap`) cuts the range of `b'` from below, as in the proof of Lemma 3 [fr:gap]. The full range of the paper is admissible in the paragraph where it is used, which treats `M^{−.003} ≤ |E| ≤ e₀`.
- TeX 11094–11120, (25.3) [low:A:3]: the Lean proof takes the tolerance `ε/8` where the paper takes `ε/4`, because the Lean statement starts leg 0 from the floor `e^{−εT_0/4}`. Both close, and the conclusion is the same.
- TeX 13748, §31.4: `TwoGauss.real_protected_of_sv` (`TwoGauss/Net.lean`) proves the statement by splitting `v = a + ib`. The paper compares the real Gram matrix with half of the complex one.
