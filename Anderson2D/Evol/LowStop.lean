module

public import Anderson2D.Evol.FixedTools
public import Anderson2D.Evol.LateBarrier

/-!
# The stop of the continuation of the columns to `T = Y³`, §13.8

The column levels of §13.8, which follow the barriers (13.34) after `T₀`, the state tests and
the stop `τ₂` with node-dependent levels, its prefix, contact and stopping-index properties, the
non-column tests with room, the comparison clause (13.3) at a node, and the column overshoot at
a grid step for three levels.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### The stop of §13.8 -/

/-- The column level of §13.8 at time `s`: the cap `L₁` while `s ≤ log T₀`, and the barrier
`b(T₀, e^s)` of (13.34) once `s > log T₀`. -/
def lowBar (L₁ T₀ : ℝ) (b : ℝ → ℝ → ℝ) (s : ℝ) : ℝ :=
  if s ≤ Real.log T₀ then L₁ else b T₀ (Real.exp s)

section Stop

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The state tests of §13.8 at node `k`: the state tests of (13.24) with the column
levels `lowBar L₁ T₀ b s_k` for the three barriers `b` of (13.34), and the levels
`ν_b`, `Z_b` of `‖ν̃ − m‖_∞` and `Z'`. -/
def lowTests (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (L₁ T₀ νb Zb : ℝ)
    (ω : GridSpace (Site l) n Ωs) (k : ℕ) : Prop :=
  typTests E 𝔪 cg ρ m g (lowBar L₁ T₀ barL (gridTime g k)) (lowBar L₁ T₀ barH (gridTime g k))
    (lowBar L₁ T₀ barU (gridTime g k)) νb Zb ω k

/-- The first node at which a state test of §13.8 fails, and `n` if none fails. -/
def lowTestStop (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (L₁ T₀ νb Zb : ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k =>
    ∀ j : ℕ, j < k → lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω j).sup id

/-- The stop of §13.8 with node-dependent column levels: the first failure of a state test, the
stopped prefix of the two sums of (13.7) at tolerances `d_M, b_M`, and the last
node `k_{T₁}` with `s ≤ log T₁`, whichever comes first. -/
def lowStop (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (L₁ T₀ T₁ νb Zb dM bM : ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ :=
  min (min (lowTestStop E 𝔪 cg ρ m g L₁ T₀ νb Zb ω) (comparisonStop E (1 / 𝔪) ρ m g dM bM ω))
    (nodeT0 g T₁)

/-- `τ₂` of §13.8: the stop `lowStop` with cap `T₁ = Y³`, `ν_b = Y^{.8}`,
`Z_b = Y^{−1/2}(log Y)⁶`, `d_M = Y^{−.45}`, `b_M = Y^{−1.3}`, `Y = Im m`. -/
def secondStop (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (L₁ T₀ : ℝ)
    (ω : GridSpace (Site l) n Ωs) : ℕ :=
  lowStop E 𝔪 cg ρ m g L₁ T₀ (m.im ^ (3 : ℝ)) (m.im ^ (0.8 : ℝ))
    (m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6) (m.im ^ (-(0.45 : ℝ))) (m.im ^ (-(1.3 : ℝ))) ω

/-- The non-column tests of §13.8 with room at node `k`: the node is good,
`‖ν̃ − m‖_∞ ≤ Y^{.8}/2`, `Z'_i ≤ Y^{−1/2}(log Y)⁶/2`, and the two sums of (13.7)
over the nodes `j ≤ k` are at most `Y^{−.45}/2` and `Y^{−1.3}/2`. -/
def lowImproved (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) : Prop :=
  comparisonStep_good E 𝔪 cg ρ m g ω k ∧
    supNorm (fun x => (rootPath E (1 / 𝔪) ρ m g ω k).getD 0 x - m) ≤ m.im ^ (0.8 : ℝ) / 2 ∧
    (∀ i, projMass l (E + ((1 / 𝔪 : ℝ) : ℂ) * m) m.im (remVar (1 / 𝔪) (gridTime g k))
      (typData E 𝔪 ρ m g ω k).G i ≤ m.im ^ (-(1 / 2 : ℝ)) * Real.log m.im ^ 6 / 2) ∧
    (comparisonInts E (1 / 𝔪) ρ m g ω (k + 1)).1 ≤ m.im ^ (-(0.45 : ℝ)) / 2 ∧
    (comparisonInts E (1 / 𝔪) ρ m g ω (k + 1)).2 ≤ m.im ^ (-(1.3 : ℝ)) / 2

/-- (13.3) at node `k` with error `C_*Δ`: the positive solution continues to
`k`, `‖ν/Y − m/Y‖_∞ + ‖Q − Q̄_s‖ ≤ C_*Δ`, `‖(I − Q)⁻¹‖ ≤ C_a` with `I − Q` invertible, and
`(1 − C_*Δ)𝓛̄_s ≼ 𝓛 ≼ (1 + C_*Δ)𝓛̄_s`. -/
def LowClause (E 𝔪 ρ Ca Cs Δ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) : Prop :=
  let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
    ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
  let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
  let c₀ := d0.β / d0.m
  let s := gridTime g k
  let Q := analyticQ d.G d.β
  (rootPath E (1 / 𝔪) ρ m g ω k).isSome ∧
    supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
      opNorm (Q - refQ (analyticQ d0.G d0.β) s) ≤ Cs * Δ ∧
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca ∧
    LoewnerLe ((1 - Cs * Δ) • refL d0.Lap c₀ s) d.Lap ∧
    LoewnerLe d.Lap ((1 + Cs * Δ) • refL d0.Lap c₀ s)

/-- Before the stop of §13.8: `τ₂ ≤ k_{T₁}`, the state tests hold at every node `j < τ₂`, and
for nonnegative tolerances both sums of (13.7) stay within `d_M, b_M` at every
node `k ≤ min(τ₂, n)`. -/
theorem lowStop_prefix (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (L₁ T₀ T₁ νb Zb dM bM : ℝ)
    (ω : GridSpace (Site l) n Ωs) :
    lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω ≤ nodeT0 g T₁ ∧
      (∀ j : ℕ, j < lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω →
        lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω j) ∧
      (0 ≤ dM → 0 ≤ bM → ∀ k : ℕ, k ≤ min (lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω) n →
        (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ dM ∧
          (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ bM) :=
  by
  classical
  have hτ : lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω =
      min (min (lowTestStop E 𝔪 cg ρ m g L₁ T₀ νb Zb ω)
        (comparisonStop E (1 / 𝔪) ρ m g dM bM ω)) (nodeT0 g T₁) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hτ]
    exact min_le_right _ _
  · set S := (Finset.range (n + 1)).filter fun k =>
      ∀ j : ℕ, j < k → lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω j with hS
    have h0 : 0 ∈ S := by
      rw [hS, Finset.mem_filter]
      exact ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    obtain ⟨k₁, hk₁, he⟩ := Finset.exists_mem_eq_sup S ⟨0, h0⟩ id
    have hT : lowTestStop E 𝔪 cg ρ m g L₁ T₀ νb Zb ω = k₁ := by
      unfold lowTestStop
      exact he
    intro j hj
    rw [hτ, hT] at hj
    exact (Finset.mem_filter.1 hk₁).2 j (lt_of_lt_of_le hj ((min_le_left _ _).trans
      (min_le_left _ _)))
  · intro hdM hbM k hk
    refine comparisonStop_prefix E (1 / 𝔪) ρ m g hdM hbM ω k (hk.trans (min_le_min ?_ le_rfl))
    rw [hτ]
    exact (min_le_left _ _).trans (min_le_right _ _)

/-- The contact at the stop of §13.8: if `τ₂ < k_{T₁}`, then a state test fails at node `τ₂`,
or one of the two sums of (13.7) over the nodes `j ≤ τ₂` exceeds its
tolerance. -/
theorem lowStop_cases (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n) (L₁ T₀ T₁ νb Zb dM bM : ℝ)
    (hdM : 0 ≤ dM) (hbM : 0 ≤ bM) (ω : GridSpace (Site l) n Ωs) :
    lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω < nodeT0 g T₁ →
      ¬ lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω (lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω) ∨
        ¬ ((comparisonInts E (1 / 𝔪) ρ m g ω
            (lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω + 1)).1 ≤ dM ∧
          (comparisonInts E (1 / 𝔪) ρ m g ω
            (lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω + 1)).2 ≤ bM) :=
  by
  classical
  intro hlt
  set T := lowTestStop E 𝔪 cg ρ m g L₁ T₀ νb Zb ω with hTdef
  set C := comparisonStop E (1 / 𝔪) ρ m g dM bM ω with hCdef
  have hτ : lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω = min (min T C) (nodeT0 g T₁) := rfl
  have hN : nodeT0 g T₁ ≤ n := by
    unfold nodeT0
    exact Finset.sup_le fun k hk =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
  have hlt' : min T C < nodeT0 g T₁ := by
    rw [hτ] at hlt
    exact (min_lt_iff.1 hlt).resolve_right (lt_irrefl _)
  have hτ' : lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω = min T C := by
    rw [hτ]
    exact min_eq_left hlt'.le
  have htests : ∀ j : ℕ, j < min T C → lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω j := by
    have h := (lowStop_prefix E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω).2.1
    rwa [hτ'] at h
  rw [hτ']
  rcases le_total T C with hTC | hCT
  · left
    rw [min_eq_left hTC] at hlt' htests ⊢
    intro hT
    have hmem : T + 1 ∈ (Finset.range (n + 1)).filter fun k =>
        ∀ j : ℕ, j < k → lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω j := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
      · exact htests j h
      · rw [h]
        exact hT
    have h : T + 1 ≤ T := Finset.le_sup (f := id) hmem
    omega
  · right
    rw [min_eq_right hCT] at hlt' ⊢
    rintro ⟨h1, h2⟩
    have hpre := comparisonStop_prefix E (1 / 𝔪) ρ m g hdM hbM ω
    have hmem : C + 1 ∈ (Finset.range (n + 1)).filter fun k => ∀ i ≤ k,
        (comparisonInts E (1 / 𝔪) ρ m g ω i).1 ≤ dM ∧
          (comparisonInts E (1 / 𝔪) ρ m g ω i).2 ≤ bM := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (C + 1) with h | h
      · exact hpre i (le_min (Nat.lt_succ_iff.1 h) (by omega))
      · obtain rfl : i = C + 1 := by omega
        exact ⟨h1, h2⟩
    have h : C + 1 ≤ C := Finset.le_sup (f := id) hmem
    omega

end Stop

section Measurable

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*}

/-- The first failed state test of §13.8 is at most `j` exactly when `j ≥ n` or a state test
fails at some node `i ≤ j`. -/
private theorem low_testStop_le_iff (E 𝔪 cg ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (L₁ T₀ νb Zb : ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ) :
    lowTestStop E 𝔪 cg ρ m g L₁ T₀ νb Zb ω ≤ j ↔
      n ≤ j ∨ ∃ i : Fin (j + 1), ¬ lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω i := by
  classical
  unfold lowTestStop
  rw [Finset.sup_le_iff]
  constructor
  · intro h
    by_cases hn : n ≤ j
    · exact Or.inl hn
    · refine Or.inr ?_
      by_contra hall
      push Not at hall
      have hmem := h (j + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        fun i hi => hall ⟨i, hi⟩⟩)
      simp only [id] at hmem
      omega
  · rintro (hn | ⟨i, hi⟩) k hk
    · have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      simp only [id]
      omega
    · obtain ⟨-, hall⟩ := Finset.mem_filter.1 hk
      simp only [id]
      by_contra hkj
      exact hi (hall i (by have := i.isLt; omega))

end Measurable

/-- In the window, the state tests of §13.8 at node `k` are decided by the past of node `k`,
and the stop of §13.8 is a stopping index from node `0`. -/
theorem lowStop_isStopIdx (aE cg Cg CL CT aρ : ℝ) :
    0 < aE → 0 < cg → 4 ≤ CL → CT ≤ 7 → 19 ≤ aρ → ∃ 𝔪₁ : ℝ, ∀ 𝔪 : ℝ, 𝔪₁ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ L₁ T₀ T₁ νb Zb dM bM : ℝ,
      (∀ k : ℕ, MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
        lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω k}) ∧
      IsStopIdx (ι := Site l) 0 (lowStop (Ωs := Ωs) E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM) :=
  by
  intro haE hcg hCL hCT haρ
  obtain ⟨𝔪₁, h⟩ := typStop_isStopIdx aE cg Cg CL CT aρ haE hcg hCL hCT haρ
  refine ⟨𝔪₁, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap n Ωs _ g hT ρ L₁ T₀ T₁ νb Zb dM bM
  have hmeas : ∀ k : ℕ, MeasurableSet[gridPast k] {ω : GridSpace (Site l) n Ωs |
      lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω k} := fun k =>
    ((h 𝔪 h𝔪 l hl hlC E hE m hm hgap n Ωs g hT 0 (lowBar L₁ T₀ barL (gridTime g k))
      (lowBar L₁ T₀ barH (gridTime g k)) (lowBar L₁ T₀ barU (gridTime g k)) νb Zb 0 0).1 k).2
  refine ⟨hmeas, fun j => ?_⟩
  rw [Nat.zero_add]
  have e : {ω : GridSpace (Site l) n Ωs | lowStop E 𝔪 cg ρ m g L₁ T₀ T₁ νb Zb dM bM ω ≤ j} =
      (({ω | n ≤ j} ∪ ⋃ i : Fin (j + 1), {ω | ¬ lowTests E 𝔪 cg ρ m g L₁ T₀ νb Zb ω i}) ∪
        {ω | comparisonStop E (1 / 𝔪) ρ m g dM bM ω ≤ j}) ∪ {ω | nodeT0 g T₁ ≤ j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, lowStop, min_le_iff,
      low_testStop_le_iff]
  rw [e]
  refine (((MeasurableSet.const _).union (MeasurableSet.iUnion fun i => ?_)).union ?_).union
    (MeasurableSet.const _)
  · exact gridPast_mono (Nat.lt_succ_iff.1 i.isLt) _ (hmeas i).compl
  · have := comparisonStop_isStopIdx (Ωs := Ωs) (l := l) E (1 / 𝔪) ρ m g dM bM j
    rwa [Nat.zero_add] at this

end Anderson2D.Evol
