module

public import Anderson2D.Stage.Defs

/-!
# The start tests and the truncated grid

The martingale primitive with the regularized derivative, the primitive tests on `[s₀/2, s₀]` that
Proposition 8 assumes, the grid truncated at a start node with its projection, the start event, and
the transport of the grid law, the node times, the path and the root by the projection.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]


/-- The martingale primitive with the regularized derivative: the coefficient at node `i` is the
`Z`-derivative at `X_i` on the good set and `0` off it. -/
def regPrimitive (g : GridNodes n) (γ : ℝ) (good : ℕ → Prop)
    (F : ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ) (ω : GridSpace (Site l) n Ωs)
    (k₁ k₂ : ℕ) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact ∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
    ∑ y, ((drawAt ω i y : ℝ) : ℂ) •
      if good i then of fun a b => fderiv ℝ (fun Z => F i Z a b) (gridX g γ i ω) (Pi.single y 1)
      else 0

/-- The primitive tests on `[s₀/2, s₀]` that Proposition 8 assumes and that
`ClGood'` does not contain: the normalized inverse `U_r^{−1/2}𝒦U_r^{−1/2}` of (13.14)
[cl:primitive] at every integer endpoint `r ∈ [s₀/2, s₀]` and at `s₀`, and the analytic powers
`diag(𝒬^j1)`, `1 ≤ j < j_max`, of (14.6) [wa:triangular], at tolerance `𝔟^{−d/100}`, with the
regularized derivative on the good set `{root continues, ‖Q‖ < 1}`. -/
def startTests (E 𝔪 𝔟 ρ : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω |
    let γ := 1 / 𝔪
    let Y := m.im
    let s₀ := dExp * Real.log 𝔟
    let tol := 𝔟 ^ (-(dExp / 100))
    let d0 := clData E γ Y (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let ν : ℕ → Site l → ℂ := fun k => (rootPath E γ ρ m g ω k).getD 0
    let dk : ℕ → RespData l := fun k => clData E γ Y (gridX g γ k ω, gridTime g k) (ν k)
    let good : ℕ → Prop := fun i =>
      (rootPath E γ ρ m g ω i).isSome ∧ opNorm (analyticQ (dk i).G (dk i).β) < 1
    let dZ : ℕ → (Site l → ℝ) → RespData l := fun i Z =>
      clData E γ Y (Z, gridTime g i) (localRoot E γ ρ (gridTime g i) (ν i) Z)
    let Uh : ℝ → Matrix (Site l) (Site l) ℂ := fun r =>
      (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (refU d0.Lap c₀ r)).map Complex.ofReal
    (∀ r : ℝ, (r = s₀ ∨ (∃ q : ℤ, r = q) ∧ s₀ / 2 ≤ r ∧ r ≤ s₀) →
      ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ → r - 1 ≤ gridTime g k₁ →
        gridTime g k₂ ≤ r →
        opNorm (regPrimitive g γ good
          (fun i Z => Uh r * (offConstInv (dZ i Z).Lap).map Complex.ofReal * Uh r) ω k₁ k₂) ≤
          tol) ∧
    ∀ j : ℕ, 1 ≤ j → j < jmax → ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ →
      opNorm (regPrimitive g γ good
        (fun i Z => diagonal ((dZ i Z).Qd ^ j *ᵥ fun _ => 1)) ω k₁ k₂) ≤ tol}

omit [NeZero l] in
/-- `min k₀ n + 1 ≤ n + 1`. -/
theorem truncLe (k₀ n : ℕ) : min k₀ n + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.min_le_right k₀ n)

/-- The seed spaces of the first `min k₀ n` steps. -/
abbrev truncΩ (Ωs : Fin (n + 1) → Type) (k₀ : ℕ) : Fin (min k₀ n + 1) → Type :=
  fun i => Ωs (Fin.castLE (truncLe k₀ n) i)

/-- The grid `g|k₀` of the first `min k₀ n` steps. -/
def truncNodes (g : GridNodes n) (k₀ : ℕ) : GridNodes (min k₀ n) where
  time i := g.time (Fin.castLE (truncLe k₀ n) i)
  time_zero := by
    have : (Fin.castLE (truncLe k₀ n) (0 : Fin (min k₀ n + 1))) = 0 := rfl
    rw [this, g.time_zero]
  strictMono := g.strictMono.comp (Fin.strictMono_castLE _)

/-- The projection `π_{k₀}` onto the first `min k₀ n` steps: seeds and draws below `k₀`, and the
draw at `k₀` (or the final draw) as the final coordinate. -/
def truncSpace (k₀ : ℕ) (ω : GridSpace (Site l) n Ωs) :
    GridSpace (Site l) (min k₀ n) (truncΩ Ωs k₀) :=
  (fun i => ω.1 (Fin.castLE (truncLe k₀ n) i),
    fun j => ω.2.1 (Fin.castLE (Nat.min_le_right k₀ n) j),
    if h : min k₀ n < n then ω.2.1 ⟨min k₀ n, h⟩ else ω.2.2)

/-- The start event of Proposition 8 on the long grid: the successful history of §13 and the start
tests on `g|k₀`, pulled back by `π_{k₀}`. -/
def startEvent (E 𝔪 𝔟 ρ Ca Cs Bs : ℝ) (jmax : ℕ) (m : ℂ) (g : GridNodes n) (k₀ : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  truncSpace k₀ ⁻¹' (ClGood' (l := l) (Ωs := truncΩ Ωs k₀) E 𝔪 𝔟 ρ Ca Cs Bs m (truncNodes g k₀) ∩
    startTests E 𝔪 𝔟 ρ jmax m (truncNodes g k₀))

end Process

/-! ### The projection on the product coordinates -/

/-- A product law restricted to its first `m` coordinates is the product of their laws. -/
private theorem pi_map_castLE {m N : ℕ} (h : m ≤ N) {α : Fin N → Type*}
    [∀ k, MeasurableSpace (α k)] (μ : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (μ k)] :
    (Measure.pi μ).map (fun x (i : Fin m) => x (Fin.castLE h i)) =
      Measure.pi (fun i => μ (Fin.castLE h i)) := by
  have hmeas : Measurable (fun x : (∀ k, α k) => fun i : Fin m => x (Fin.castLE h i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : (∀ k, α k) => fun i : Fin m => x (Fin.castLE h i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k : Fin N =>
        if hk : (k : ℕ) < m then (s ⟨k, hk⟩ : Set (α k)) else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro hx k
      split_ifs with hk
      · exact hx ⟨k, hk⟩
      · trivial
    · intro hx i
      have := hx (Fin.castLE h i)
      rwa [dite_eq_left (show ((Fin.castLE h i : Fin N) : ℕ) < m from i.isLt)] at this
  rw [hpre, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · intro k hk
    have hk' : ¬ (k : ℕ) < m := fun hlt => hk ⟨⟨k, hlt⟩, rfl⟩
    rw [dite_eq_right hk', measure_univ]
  · intro i
    rw [dite_eq_left (show ((Fin.castLE h i : Fin N) : ℕ) < m from i.isLt)]
    rfl

/-- I.i.d. coordinates: the first `K` coordinates and the coordinate `K` of a product law are
independent with the same laws. -/
private theorem pi_map_castLE_at {K N : ℕ} (h : K < N) {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin N => ν).map
        (fun x => ((fun j : Fin K => x (Fin.castLE h.le j)), x ⟨K, h⟩)) =
      (Measure.pi fun _ : Fin K => ν).prod ν := by
  have hR : Measurable (fun x : Fin N → β => fun i : Fin (K + 1) =>
      x (Fin.castLE (Nat.succ_le_of_lt h) i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hcomp : (fun x : Fin N → β => ((fun j : Fin K => x (Fin.castLE h.le j)), x ⟨K, h⟩)) =
      (Prod.swap ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => β) (Fin.last K)) ∘
        (fun x : Fin N → β => fun i : Fin (K + 1) => x (Fin.castLE (Nat.succ_le_of_lt h) i)) := by
    funext x
    ext j
    · simp [MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    · simp [MeasurableEquiv.piFinSuccAbove_apply]
      rfl
  rw [hcomp, ← Measure.map_map (measurable_swap.comp (MeasurableEquiv.measurable _)) hR,
    pi_map_castLE (Nat.succ_le_of_lt h) (fun _ : Fin N => ν),
    ← Measure.map_map measurable_swap (MeasurableEquiv.measurable _),
    (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => ν) (Fin.last K)).map_eq,
    Measure.prod_swap]

section Transport

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The node times of `g|k₀` are those of `g` up to `min k₀ n`. -/
theorem trunc_time (g : GridNodes n) (k₀ i : ℕ) (hi : i ≤ min k₀ n) :
    gridTime (truncNodes g k₀) i = gridTime g i := by
  simp only [gridTime, truncNodes]
  congr 1
  ext
  simp only [Fin.val_castLE]
  omega

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The native path on `g|k₀` read at `π_{k₀}ω` is the native path of `ω` up to `min k₀ n`. -/
theorem trunc_X (g : GridNodes n) (k₀ : ℕ) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hi : i ≤ min k₀ n) :
    gridX (truncNodes g k₀) γ i (truncSpace k₀ ω) = gridX g γ i ω := by
  funext x
  unfold gridX
  refine Fintype.sum_of_injective (Fin.castLE (Nat.min_le_right k₀ n))
    (Fin.castLE_injective _) _ _ ?_ ?_
  · intro j hj
    have : ¬ (j : ℕ) < i := fun hlt => hj ⟨⟨j, by omega⟩, rfl⟩
    rw [ite_eq_right this]
  · intro j
    rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The root of Proposition 7 on `g|k₀` read at `π_{k₀}ω` is the root of `ω` up to
`min k₀ n`. -/
theorem trunc_root (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (k₀ : ℕ)
    (ω : GridSpace (Site l) n Ωs) :
    ∀ i, i ≤ min k₀ n →
      rootPath E γ ρ m (truncNodes g k₀) (truncSpace k₀ ω) i = rootPath E γ ρ m g ω i
  | 0, hi => by
    rw [rootPath, rootPath, trunc_X g k₀ γ ω 0 hi, trunc_time g k₀ 0 hi]
  | i + 1, hi => by
    rw [rootPath, rootPath, trunc_root E γ ρ m g k₀ ω i (by omega), trunc_X g k₀ γ ω (i + 1) hi,
      trunc_time g k₀ (i + 1) hi]

omit [NeZero l] in
/-- The mesh of `g|k₀` is at most the mesh of `g`. -/
private theorem trunc_mesh (g : GridNodes n) (k₀ : ℕ) : (truncNodes g k₀).mesh ≤ g.mesh := by
  have hnn : 0 ≤ g.mesh :=
    Real.iSup_nonneg fun k => sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  rcases isEmpty_or_nonempty (Fin (min k₀ n)) with hK | hK
  · rw [GridNodes.mesh, Real.iSup_of_isEmpty]
    exact hnn
  · refine ciSup_le fun k => ?_
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove (Fin.castLE (Nat.min_le_right k₀ n) k)

end Transport

/-- The start transport: `π_{k₀}` pushes the grid law to the grid law of the first `min k₀ n`
steps; the native path, the node times and the §13 root agree below `k₀`; the truncated grid
keeps the mesh condition. -/
theorem truncSpace_law {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (k₀ : ℕ) :
    (gridMeasure (ι := Site l) P).map (truncSpace k₀) =
      gridMeasure (fun i => P (Fin.castLE (truncLe k₀ n) i)) ∧
    ∀ (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (i : ℕ), i ≤ min k₀ n →
      gridTime (truncNodes g k₀) i = gridTime g i ∧
      gridX (truncNodes g k₀) γ i (truncSpace k₀ ω) = gridX g γ i ω ∧
      rootPath E γ ρ m (truncNodes g k₀) (truncSpace k₀ ω) i = rootPath E γ ρ m g ω i ∧
    ∀ (g : GridNodes n) (V A : ℝ), g.MeshCond V A → (truncNodes g k₀).MeshCond V A := by
  have hG : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  refine ⟨?_, fun E γ ρ m g ω i hi => ⟨trunc_time g k₀ i hi, trunc_X g k₀ γ ω i hi,
    trunc_root E γ ρ m g k₀ ω i hi, fun g' V A h => (trunc_mesh g' k₀).trans h⟩⟩
  have hS : Measurable (fun x : (∀ k, Ωs k) => fun i : Fin (min k₀ n + 1) =>
      x (Fin.castLE (truncLe k₀ n) i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hD : Measurable (fun d : Fin n → Site l → ℝ => fun j : Fin (min k₀ n) =>
      d (Fin.castLE (Nat.min_le_right k₀ n) j)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  unfold gridMeasure
  by_cases h : min k₀ n < n
  · have hF : Measurable (fun d : Fin n → Site l → ℝ =>
        ((fun j : Fin (min k₀ n) => d (Fin.castLE h.le j)), d ⟨min k₀ n, h⟩)) :=
      hD.prodMk (measurable_pi_apply _)
    have hT : (truncSpace k₀ : GridSpace (Site l) n Ωs → _) =
        Prod.map (fun x : (∀ k, Ωs k) => fun i : Fin (min k₀ n + 1) =>
          x (Fin.castLE (truncLe k₀ n) i))
          ((fun d : Fin n → Site l → ℝ =>
            ((fun j : Fin (min k₀ n) => d (Fin.castLE h.le j)), d ⟨min k₀ n, h⟩)) ∘
              Prod.fst) := by
      funext ω
      simp only [truncSpace, dite_eq_left h]
      rfl
    rw [hT, ← Measure.map_prod_map _ _ hS (hF.comp measurable_fst), pi_map_castLE,
      ← Measure.map_map hF measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      pi_map_castLE_at h]
  · have hT : (truncSpace k₀ : GridSpace (Site l) n Ωs → _) =
        Prod.map (fun x : (∀ k, Ωs k) => fun i : Fin (min k₀ n + 1) =>
          x (Fin.castLE (truncLe k₀ n) i))
          (Prod.map (fun d : Fin n → Site l → ℝ => fun j : Fin (min k₀ n) =>
            d (Fin.castLE (Nat.min_le_right k₀ n) j)) id) := by
      funext ω
      simp only [truncSpace, dite_eq_right h]
      rfl
    rw [hT, ← Measure.map_prod_map _ _ hS (hD.prodMap measurable_id), pi_map_castLE,
      ← Measure.map_prod_map _ _ hD measurable_id, pi_map_castLE, Measure.map_id]

end Anderson2D.Stage
