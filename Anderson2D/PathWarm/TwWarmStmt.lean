module

public import Anderson2D.PathWarm.TwUnitFrame
public import Anderson2D.PathWarm.TwCaps
public import Anderson2D.Stage.CellsJoin

/-!
# The statement of Proposition 16

The bounds, the prefix predicate and the statement of Proposition 16 [tw:warm] over per-join cells.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Fourier Anderson2D.CommonJump Anderson2D.Stage

noncomputable section

namespace Anderson2D.PathWarm

variable {l : ℕ} [NeZero l]

/-- The bounds of Proposition 16 [tw:warm] at one state of time `s`: (14.2) [wa:ordinary] with
`A, B_♭` of (20.1), the rest of (20.2) [tw:bounds], the first line of (14.3) [wa:spatial], and
for `s ≥ 31 log 𝔪` its second line and `J_{m'} ≤ C_{m'}` for `m' ≤ M_o`. -/
def TwGood (d d₀ : RespData l) (m : ℂ) (s 𝔪 𝔟 Bs CP C Δ aS bS : ℝ) (Fam : Set (Site l → ℝ))
    (Mo : ℕ) (Cm : ℕ → ℝ) : Prop :=
  let s₀ := dExp * Real.log 𝔟
  let Λ := Real.log 𝔪
  Ordinary d d₀ (d₀.β / d₀.m) s m 𝔟 Λ (twA 𝔪 𝔟 s₀ s) (twBflat Bs 𝔪 𝔟 s₀ s) CP C Δ ∧
    TwBounds d 𝔪 (twB Bs 𝔪 𝔟 s₀ s) Δ ∧ SpatialFirst d Fam aS bS (capLen 𝔟 s₀ s) C ∧
    (31 * Λ ≤ s → SpatialLate d aS bS (capLen 𝔟 s₀ s) C ∧ ∀ m' : ℕ, m' ≤ Mo → d.J m' ≤ Cm m')

section Run

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The shape of the conclusions of Propositions 16–18: the start event has probability at least
`1 − p₀` and is measurable at the first join, the pass event of stage `j` is measurable at join
`j + 1`, the rejection at stage `j` has conditional probability at most `r` given the past at
join `j`, every reached history satisfies `OnReached`, and success satisfies `OnLast`. -/
def WarmConcl (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k : ℕ → ℕ) (N : ℕ)
    (Start : Set (GridSpace (Site l) n Ωs)) (Pass : ℕ → Set (GridSpace (Site l) n Ωs))
    (r p₀ : ℝ) (OnReached : ℕ → GridSpace (Site l) n Ωs → Prop)
    (OnLast : GridSpace (Site l) n Ωs → Prop) : Prop :=
  1 - p₀ ≤ (gridMeasure P).real Start ∧ MeasurableSet[gridPast (k 0)] Start ∧
    (∀ j, MeasurableSet[gridPast (k (j + 1))] (Pass j)) ∧
    (∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (stageRej Start Pass j) r) ∧
    (∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j, OnReached j ω) ∧
    ∀ ω ∈ stageReached Start Pass N, OnLast ω

/-- The prefix bounds of Proposition 16 [tw:warm] on a history reached at stage `j`: `TwGood` at
every node from the first join through join `j`, at every incoming join state, the hypotheses of
Proposition 9 [co:jump] at every incoming join state, and `J(s₀−) ≤ 𝔟^{.0033}`. -/
def TwPrefix' {κc : Type} (E 𝔪 𝔟 ρ Bs CP C Δ aS bS : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κc) (k : ℕ → ℕ) (Fam : Set (Site l → ℝ))
    (Mo : ℕ) (Cm : ℕ → ℝ) (j : ℕ) (ω : GridSpace (Site l) n Ωs) : Prop :=
  let d₀ := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let s₀ := dExp * Real.log 𝔟
  (stagePre' E 𝔪 𝔟 ρ m g c k ω 0).J 0 ≤ 𝔟 ^ (0.0033 : ℝ) ∧
  (∀ i, k 0 ≤ i → i ≤ k j →
    TwGood (stageData' E 𝔪 𝔟 ρ m g c k ω i) d₀ m (gridTime g i) 𝔪 𝔟 Bs CP C Δ aS bS Fam Mo Cm) ∧
  ∀ j' ≤ j,
    TwGood (stagePre' E 𝔪 𝔟 ρ m g c k ω j') d₀ m (gridTime g (k j')) 𝔪 𝔟 Bs CP C Δ aS bS Fam
      Mo Cm ∧
    Stage.JumpHyp (stagePre' E 𝔪 𝔟 ρ m g c k ω j') d₀ (d₀.β / d₀.m) (gridTime g (k j')) 𝔪 𝔟
      (twA 𝔪 𝔟 s₀ (gridTime g (k j'))) (twBflat Bs 𝔪 𝔟 s₀ (gridTime g (k j'))) C aS bS
      (capLen 𝔟 s₀ (gridTime g (k j')))

end Run

/-- The caps `B_♭` and `B` of (20.1) [tw:caps]: `B_♭ ≤ B`. -/
theorem twBflat_le_twB {Bs 𝔪 𝔟 s₀ s : ℝ} (h𝔪 : 0 < 𝔪) :
    twBflat Bs 𝔪 𝔟 s₀ s ≤ twB Bs 𝔪 𝔟 s₀ s := by
  unfold twB
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg h𝔪.le _) (Real.exp_pos _).le)

end Anderson2D.PathWarm
