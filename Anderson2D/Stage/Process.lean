module

public import Anderson2D.Return.JumpDefs

/-!
# The corrected process of Proposition 8

Stage divisions and correction families at the joins, the state for a corrected base matrix, the
run of a stage, the installed correction, the incoming state and the corrected root at a join,
and the corrected process at every node; its causality in the correction family, its value at a
join (the continued state of Proposition 9), before the first join, and inside a stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-- A deterministic stage division of `[s₀, s_w]`: join nodes `k_0 < ⋯ < k_N` of
the grid with `s_{k_0} = s₀`, `s_{k_N} = s_w` and stage lengths in `[L₀, 2L₀]`. -/
def IsStageDiv {n : ℕ} (g : GridNodes n) (L₀ s₀ sw : ℝ) (N : ℕ) (k : ℕ → ℕ) : Prop :=
  StrictMono k ∧ k N ≤ n ∧ gridTime g (k 0) = s₀ ∧ gridTime g (k N) = sw ∧
  ∀ j < N, L₀ ≤ gridTime g (k (j + 1)) - gridTime g (k j) ∧
    gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀

/-- A correction family at the joins: a cell partition and, at every join `j` and
history `ω`, a metric `V_{j,i}(ω)` and a correction `Φ_{j,i}(ω)` per cell. -/
structure StageCorr (l : ℕ) [NeZero l] (Ω : Type*) (κ : Type*) where
  /-- The cell of each site. -/
  cell : Site l → κ
  /-- The metric of each cell at each join. -/
  V : ℕ → Ω → κ → Matrix (Site l) (Site l) ℝ
  /-- The correction of each cell at each join. -/
  Φ : ℕ → Ω → κ → Matrix (Site l) (Site l) ℝ

section Process

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The state (11.1) for the base matrix `H₀`: `K = 𝔪/Y`, `β = Y²γe^{−s}`,
`G = Y⁻¹(H₀ + diag(Z) − E − γe^{−s}diag(ν))⁻¹` and the field `ν/Y`, for the physical root `ν`. -/
def baseData (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : RespData l :=
  ⟨1 / (γ * Y), Y ^ 2 * remVar γ p.2,
    ((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)⁻¹,
    fun x => ν x / (Y : ℂ)⟩

/-- One continuation step for the base matrix `H₀`: the unique positive root of (4.2) for
`H₀ + diag(Z)` at `β = γe^{−s}` within sup-distance `ρ` of `ν₀`, or `none`. -/
def baseStep (H0 : Matrix (Site l) (Site l) ℂ) (E γ ρ : ℝ) (p : (Site l → ℝ) × ℝ)
    (ν₀ : Site l → ℂ) : Option (Site l → ℂ) := by
  classical
  exact if h : ∃! ν : Site l → ℂ,
      IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν ∧ ∀ x, ‖ν x - ν₀ x‖ ≤ ρ
    then some h.exists.choose else none

/-- The run of a stage with base `H₀` from node `k₀` and root `ν₀`, `r` nodes later. -/
def baseRun (H0 : Matrix (Site l) (Site l) ℂ) (E γ ρ : ℝ) (g : GridNodes n)
    (ω : GridSpace (Site l) n Ωs) (k₀ : ℕ) (ν₀ : Option (Site l → ℂ)) :
    ℕ → Option (Site l → ℂ)
  | 0 => ν₀
  | r + 1 => (baseRun H0 E γ ρ g ω k₀ ν₀ r).bind
      (baseStep H0 E γ ρ (gridX g γ (k₀ + r + 1) ω, gridTime g (k₀ + r + 1)))

/-- The installed correction `ℰ_j = Σ_i V_{j,i}^{−1/2}Φ_{j,i}V_{j,i}^{−1/2}` of (15.1) [co:metric]
at join `j`, over the cells that contain a site, with `Φ` symmetrized. -/
def stageCorrE {Ω κ : Type*} (c : StageCorr l Ω κ) (j : ℕ) (ω : Ω) :
    Matrix (Site l) (Site l) ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.image c.cell,
    install (cellBlock c.cell i (c.V j ω i)) ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ))

/-- The base matrix before join `j`: the hopping plus `Y⁻¹Σ_{j'<j}ℰ_{j'}` (adding `ℰ` to
`H^sc = Y(H − E)` of (11.1) adds `ℰ/Y` to `H`). -/
def stageBase {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) (j : ℕ) :
    Matrix (Site l) (Site l) ℂ :=
  hopping l + ((Y⁻¹ : ℝ) : ℂ) • (∑ j' ∈ Finset.range j, stageCorrE c j' ω).map Complex.ofReal

/-- The state at join `j` before its correction, for a given physical root. -/
def stagePreOf {κ : Type*} (E 𝔪 : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) : RespData l :=
  baseData (stageBase m.im c ω j) E (1 / 𝔪) m.im (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j))
    (ν.getD 0)

/-- The physical root after the correction at join `j`: `Y` times the field of `jumpState` in
the `t_*`-ball, or `none` when the incoming root failed or the fixed point is not unique. -/
def stagePost {κ : Type*} (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ)) : Option (Site l → ℂ) := by
  classical
  exact ν.bind fun _ =>
    if JumpOk (stagePreOf E 𝔪 m g c k ω j ν) (stageCorrE c j ω) (tStar 𝔟) then
      some fun x => (m.im : ℂ) *
        (jumpState (stagePreOf E 𝔪 m g c k ω j ν) (stageCorrE c j ω) (tStar 𝔟)).ν x
    else none

/-- The physical root arriving at join `j`: the §13 root at `k₀`, then the run of stage `j − 1`
from the corrected root at `k_{j−1}` with base `H₀^{(j)}`. -/
def stagePreRoot {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs) :
    ℕ → Option (Site l → ℂ)
  | 0 => rootPath E (1 / 𝔪) ρ m g ω (k 0)
  | j + 1 => baseRun (stageBase m.im c ω (j + 1)) E (1 / 𝔪) ρ g ω (k j)
      (stagePost E 𝔪 𝔟 m g c k ω j (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j)) (k (j + 1) - k j)

/-- The incoming state of the corrected process at join `j` (before its correction). -/
def stagePre {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : RespData l :=
  stagePreOf E 𝔪 m g c k ω j (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j)

/-- The last join at or before node `i`. -/
def lastJoin (k : ℕ → ℕ) (i : ℕ) : ℕ := Nat.findGreatest (fun j => k j ≤ i) i

/-- The physical root of the corrected process at node `i` (after the correction at a join). -/
def stageRoot {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : Option (Site l → ℂ) :=
  if i < k 0 then rootPath E (1 / 𝔪) ρ m g ω i else
    baseRun (stageBase m.im c ω (lastJoin k i + 1)) E (1 / 𝔪) ρ g ω (k (lastJoin k i))
      (stagePost E 𝔪 𝔟 m g c k ω (lastJoin k i) (stagePreRoot E 𝔪 𝔟 ρ m g c k ω (lastJoin k i)))
      (i - k (lastJoin k i))

/-- The corrected process of Proposition 8 at node `i` (after the correction at a join). -/
def stageData {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (i : ℕ) : RespData l :=
  if i < k 0 then
    clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i)
      ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)
  else
    baseData (stageBase m.im c ω (lastJoin k i + 1)) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) i ω, gridTime g i) ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0)

end Process

section ProcessPins

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The base matrix before the first join is the hopping matrix. -/
private theorem stageBase_zero {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) :
    stageBase Y c ω 0 = hopping l := by
  ext x z
  simp [stageBase]

/-- The base matrix after join `j` adds `ℰ_j/Y`. -/
private theorem stageBase_succ {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) (j : ℕ) :
    stageBase Y c ω (j + 1) =
      stageBase Y c ω j + ((Y⁻¹ : ℝ) : ℂ) • (stageCorrE c j ω).map Complex.ofReal := by
  ext x z
  simp [stageBase, Finset.sum_range_succ, Matrix.sum_apply, mul_add, add_assoc]

/-- The base matrices have real entries. -/
private theorem stageBase_im {Ω κ : Type*} (Y : ℝ) (c : StageCorr l Ω κ) (ω : Ω) (j : ℕ)
    (x z : Site l) : (stageBase Y c ω j x z).im = 0 := by
  simp [stageBase, hopping, apply_ite Complex.im]

/-- The installed correction at join `j` reads the family only at join `j`. -/
private theorem stageCorrE_congr {Ω κ : Type*} (c c' : StageCorr l Ω κ) (hcell : c.cell = c'.cell)
    (j : ℕ) (ω : Ω) (hV : c.V j ω = c'.V j ω) (hΦ : c.Φ j ω = c'.Φ j ω) :
    stageCorrE c j ω = stageCorrE c' j ω := by
  simp only [stageCorrE, hcell, hV, hΦ]

/-- The base matrix before join `j` reads the corrections at joins `< j` only. -/
private theorem stageBase_congr {Ω κ : Type*} (Y : ℝ) (c c' : StageCorr l Ω κ) (ω : Ω) (j : ℕ)
    (hE : ∀ j' < j, stageCorrE c j' ω = stageCorrE c' j' ω) :
    stageBase Y c ω j = stageBase Y c' ω j := by
  unfold stageBase
  rw [Finset.sum_congr rfl fun j' hj' => hE j' (Finset.mem_range.1 hj')]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The corrected root at join `j` reads the corrections at joins `≤ j` only. -/
private theorem stagePost_congr {κ : Type*} (E 𝔪 𝔟 : ℝ) (m : ℂ) (g : GridNodes n)
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (ν : Option (Site l → ℂ))
    (hE : ∀ j' ≤ j, stageCorrE c j' ω = stageCorrE c' j' ω) :
    stagePost E 𝔪 𝔟 m g c k ω j ν = stagePost E 𝔪 𝔟 m g c' k ω j ν := by
  have hB := stageBase_congr m.im c c' ω j fun j' hj' => hE j' hj'.le
  have hP : stagePreOf E 𝔪 m g c k ω j ν = stagePreOf E 𝔪 m g c' k ω j ν := by
    simp only [stagePreOf, hB]
  unfold stagePost
  rw [hP, hE j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The incoming root at join `j` reads the corrections at joins `< j` only. -/
private theorem stagePreRoot_congr {κ : Type*} (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs) :
    ∀ j, (∀ j' < j, stageCorrE c j' ω = stageCorrE c' j' ω) →
      stagePreRoot E 𝔪 𝔟 ρ m g c k ω j = stagePreRoot E 𝔪 𝔟 ρ m g c' k ω j
  | 0, _ => rfl
  | j + 1, hE => by
    have ih := stagePreRoot_congr E 𝔪 𝔟 ρ m g c c' k ω j fun j' hj' => hE j' (by omega)
    simp only [stagePreRoot]
    rw [stageBase_congr m.im c c' ω (j + 1) hE, ih,
      stagePost_congr E 𝔪 𝔟 m g c c' k ω j _ fun j' hj' => hE j' (by omega)]

/-- The last join of a node of stage `j` is `j`. -/
private theorem lastJoin_eq {k : ℕ → ℕ} (hk : StrictMono k) {j i : ℕ} (hi : k j ≤ i)
    (hi' : i < k (j + 1)) : lastJoin k i = j := by
  unfold lastJoin
  rw [Nat.findGreatest_eq_iff]
  refine ⟨(hk.le_apply).trans hi, fun _ => hi, fun j' hj' _ h => ?_⟩
  exact absurd (hi'.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)

/-- A continuation step returns a positive root at its state. -/
private theorem contStep_root {E γ ρ : ℝ} {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ}
    (h : contStep E γ ρ p ν₀ = some ν) : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν := by
  unfold contStep at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'.exists.choose_spec.1

/-- A step with base `H₀` returns a positive root for `H₀ + diag(Z)` at its state. -/
private theorem baseStep_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ}
    {p : (Site l → ℝ) × ℝ} {ν₀ ν : Site l → ℂ} (h : baseStep H0 E γ ρ p ν₀ = some ν) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  unfold baseStep at h
  split_ifs at h with h'
  obtain rfl := Option.some.inj h
  exact h'.exists.choose_spec.1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The §13 root is a positive root at each node where it exists. -/
private theorem rootPath_root {E γ ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} : ∀ (i : ℕ) {ν : Site l → ℂ}, rootPath E γ ρ m g ω i = some ν →
      IsPositiveRoot (respHam (gridX g γ i ω)) E (remVar γ (gridTime g i)) ν
  | 0, _, h => by
    have h' := contStep_root h
    exact h'
  | i + 1, _, h => by
    rw [rootPath] at h
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h
    have h' := contStep_root h2
    exact h'

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A stage run after at least one step is a positive root at its node. -/
private theorem baseRun_root {H0 : Matrix (Site l) (Site l) ℂ} {E γ ρ : ℝ} {g : GridNodes n}
    {ω : GridSpace (Site l) n Ωs} {k₀ : ℕ} {ν₀ : Option (Site l → ℂ)} (r : ℕ) {ν : Site l → ℂ}
    (h : baseRun H0 E γ ρ g ω k₀ ν₀ (r + 1) = some ν) :
    IsPositiveRoot (respHam' H0 (gridX g γ (k₀ + r + 1) ω)) E
      (remVar γ (gridTime g (k₀ + r + 1))) ν := by
  rw [baseRun] at h
  obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.1 h
  have h' := baseStep_root h2
  exact h'

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The incoming root at join `j` is a positive root for the base `H₀^{(j)}` at node `k_j`. -/
private theorem stagePreRoot_root {κ : Type*} {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {c : StageCorr l (GridSpace (Site l) n Ωs) κ} {k : ℕ → ℕ} (hk : StrictMono k)
    {ω : GridSpace (Site l) n Ωs} : ∀ (j : ℕ) {ν : Site l → ℂ},
      stagePreRoot E 𝔪 𝔟 ρ m g c k ω j = some ν →
      IsPositiveRoot (respHam' (stageBase m.im c ω j) (gridX g (1 / 𝔪) (k j) ω)) E
        (remVar (1 / 𝔪) (gridTime g (k j))) ν
  | 0, _, h => by
    rw [stageBase_zero]
    exact rootPath_root (k 0) h
  | j + 1, _, h => by
    obtain ⟨r, hr⟩ : ∃ r, k (j + 1) - k j = r + 1 :=
      ⟨k (j + 1) - k j - 1, by have := hk (Nat.lt_add_one j); omega⟩
    have hn : k j + r + 1 = k (j + 1) := by have := hk (Nat.lt_add_one j); omega
    simp only [stagePreRoot, hr] at h
    have := baseRun_root r h
    rwa [hn] at this

/-- Scaling a matrix by a nonzero real scales its inverse by the reciprocal. -/
private theorem inv_ofReal_smul {Y : ℝ} (hY : Y ≠ 0) (A : Matrix (Site l) (Site l) ℂ) :
    ((Y : ℂ) • A)⁻¹ = ((Y⁻¹ : ℝ) : ℂ) • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · have : Invertible (Y : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.2 hY)
    rw [Matrix.inv_smul A _ hA, invOf_eq_inv]
    push_cast
    rfl
  · have h : ¬ IsUnit ((Y : ℂ) • A).det := by
      rw [Matrix.det_smul]
      exact fun h => hA (isUnit_of_mul_isUnit_right h)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

/-- The join identity behind Proposition 9 [co:jump]: the state (11.1) for the base `H₀ + ℰ/Y` at
the corrected root `Y(ν/Y + y u)` is the continued state of `ℰ` at the state (11.1) for `H₀` at a
positive root `ν`. -/
private theorem baseData_jump (H0 : Matrix (Site l) (Site l) ℂ) (hH0 : ∀ x z, (H0 x z).im = 0)
    (ℰ : Matrix (Site l) (Site l) ℝ) (E γ Y t : ℝ) (hγ : 0 < γ) (hY : 0 < Y)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ)
    (hν : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν)
    (hok : JumpOk (baseData H0 E γ Y p ν) ℰ t) :
    baseData (H0 + ((Y⁻¹ : ℝ) : ℂ) • ℰ.map Complex.ofReal) E γ Y p
      (fun x => (Y : ℂ) * (jumpState (baseData H0 E γ Y p ν) ℰ t).ν x) =
      jumpState (baseData H0 E γ Y p ν) ℰ t := by
  classical
  set d := baseData H0 E γ Y p ν with hd
  set b := remVar γ p.2 with hb
  set P := fieldPencil (respHam' H0 p.1) E b ν with hP
  have hb0 : 0 < b := mul_pos hγ (Real.exp_pos _)
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hβ : d.β = Y ^ 2 * b := rfl
  have hβ0 : 0 < d.β := by rw [hβ]; positivity
  have hdν : ∀ x, d.ν x = ν x / (Y : ℂ) := fun x => rfl
  have hy : ∀ x, d.y x = (ν x).im / Y := fun x => by
    simp only [RespData.y, hdν, Complex.div_ofReal_im]
  have hy0 : ∀ x, 0 < d.y x := fun x => by rw [hy]; exact div_pos (hν.2.2 x) hY
  have hsy : ∀ x, Real.sqrt (d.y x) ≠ 0 := fun x => (Real.sqrt_pos.2 (hy0 x)).ne'
  have hsb : Real.sqrt d.β ≠ 0 := (Real.sqrt_pos.2 hβ0).ne'
  have hG : d.G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  -- `C⁻¹` in terms of the pencil `P`
  set M : Matrix (Site l) (Site l) ℂ := Matrix.of fun a z =>
    ((Y / d.β * (Real.sqrt (d.y a))⁻¹ * (Real.sqrt (d.y z))⁻¹ : ℝ) : ℂ) * P a z with hM
  have hC : d.C = diagonal (fun a => ((d.β * Y⁻¹ * Real.sqrt (d.y a) : ℝ) : ℂ)) * P⁻¹ *
      diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) := by
    ext a z
    simp only [RespData.C, hG, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hM' : M = diagonal (fun a => (((Real.sqrt (d.y a))⁻¹ : ℝ) : ℂ)) * P *
      diagonal (fun a => ((Y / d.β * (Real.sqrt (d.y a))⁻¹ : ℝ) : ℂ)) := by
    ext a z
    simp only [hM, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    push_cast
    ring
  have hCM : d.C * M = 1 := by
    have h1 : diagonal (fun a => ((Real.sqrt (d.y a) : ℝ) : ℂ)) *
        diagonal (fun a => (((Real.sqrt (d.y a))⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext a
      push_cast
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hsy a))
    rw [hC, hM']
    rw [show ∀ A B C D F G : Matrix (Site l) (Site l) ℂ,
        A * B * C * (D * F * G) = A * (B * (C * D) * F) * G by
          intros; simp only [Matrix.mul_assoc], h1, Matrix.mul_one, nonsing_inv_mul P hν.1,
      Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    push_cast
    have h1' := Complex.ofReal_ne_zero.2 hβ0.ne'
    have h2' := Complex.ofReal_ne_zero.2 (hsy a)
    field_simp
  have hCinv : d.C⁻¹ = M := Matrix.inv_eq_right_inv hCM
  -- `C⁻¹ = L − i`
  have hLM : (realL d).map Complex.ofReal - Complex.I • (1 : Matrix (Site l) (Site l) ℂ) = M := by
    ext x z
    apply Complex.ext
    · simp [realL, hCinv, Matrix.one_apply, apply_ite Complex.re]
    · simp only [realL, hCinv, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply,
        Complex.ofReal_im, Matrix.smul_apply, smul_eq_mul, Complex.mul_im, Matrix.one_apply, hM,
        Complex.ofReal_re, hP, fieldPencil, respHam', Matrix.add_apply, diagonal_apply]
      split_ifs with hxz
      · subst hxz
        simp only [Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.add_im]
        have hs : Real.sqrt (d.y x) * Real.sqrt (d.y x) = d.y x := Real.mul_self_sqrt (hy0 x).le
        have hνx := (hν.2.2 x).ne'
        rw [hH0, Complex.I_re, Complex.I_im]
        simp only [zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one, zero_sub]
        rw [mul_assoc (Y / d.β), ← mul_inv, hs, hy x, hβ]
        field_simp
      · simp [hH0]
  -- the continued state
  set u := hok.exists.choose with hu
  set Dr : Matrix (Site l) (Site l) ℂ := diagonal (fun x => ((jumpRinv d x : ℝ) : ℂ)) with hDr
  set P' := fieldPencil (respHam' (H0 + ((Y⁻¹ : ℝ) : ℂ) • ℰ.map Complex.ofReal) p.1) E b
    (fun x => (Y : ℂ) * (d.ν x + (d.y x : ℂ) * u x)) with hP'
  have hJ : jumpState d ℰ t = ⟨d.m, d.β,
      Dr * (CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u)⁻¹ * Dr,
      fun x => d.ν x + (d.y x : ℂ) * u x⟩ := by
    simp only [jumpState, hok, ↓reduceDIte, Matrix.diagonal_map Complex.ofReal_zero]
    rfl
  have hpen : CommonJump.pencil (realL d) 1 (jumpPhi d ℰ) u = Dr * ((Y : ℂ) • P') * Dr := by
    rw [CommonJump.pencil, hLM, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    ext x z
    simp only [hM, hP', hP, jumpPhi, hDr, fieldPencil, respHam', Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, diagonal_apply, Matrix.one_apply]
    have hr : ∀ x, jumpRinv d x = (Real.sqrt d.β)⁻¹ * (Real.sqrt (d.y x))⁻¹ := fun x => by
      rw [jumpRinv, Real.sqrt_mul hβ0.le, mul_inv]
    have hA : ((Real.sqrt d.β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsb
    have hBx : ((Real.sqrt (d.y x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hsy x)
    have hBz : ((Real.sqrt (d.y z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hsy z)
    have hβC : (d.β : ℂ) = (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt hβ0.le).symm
    have hbC : (b : ℂ) = (Real.sqrt d.β : ℂ) * (Real.sqrt d.β : ℂ) / (Y : ℂ) ^ 2 := by
      rw [← hβC, hβ]
      push_cast
      field_simp
    have hyC : (d.y x : ℂ) = (Real.sqrt (d.y x) : ℂ) * (Real.sqrt (d.y x) : ℂ) := by
      exact_mod_cast (Real.mul_self_sqrt (hy0 x).le).symm
    rw [hr x, hr z]
    push_cast
    rw [hbC, hyC, hβC]
    split_ifs with hxz
    · subst hxz
      rw [hdν]
      field_simp
      ring
    · field_simp
      ring
  have hDr1 : IsUnit Dr.det := by
    rw [hDr, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro x _
    rw [jumpRinv]
    exact Complex.ofReal_ne_zero.2
      (inv_ne_zero (Real.sqrt_pos.2 (mul_pos hβ0 (hy0 x))).ne')
  rw [hJ]
  simp only [baseData, RespData.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [← hP', hpen, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_ofReal_smul hY.ne']
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDr1, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDr1, Matrix.mul_one]
  · funext x
    field_simp

/-- the incoming state at join `j` reads the correction family only at joins `< j`. -/
theorem stagePre_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (hcell : c.cell = c'.cell) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : ∀ j' < j, c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    stagePreRoot E 𝔪 𝔟 ρ m g c k ω j = stagePreRoot E 𝔪 𝔟 ρ m g c' k ω j ∧
      stagePre E 𝔪 𝔟 ρ m g c k ω j = stagePre E 𝔪 𝔟 ρ m g c' k ω j := by
  have hE : ∀ j' < j, stageCorrE c j' ω = stageCorrE c' j' ω := fun j' hj' =>
    stageCorrE_congr c c' hcell j' ω (h j' hj').1 (h j' hj').2
  have hR := stagePreRoot_congr E 𝔪 𝔟 ρ m g c c' k ω j hE
  refine ⟨hR, ?_⟩
  simp only [stagePre, stagePreOf, hR, stageBase_congr m.im c c' ω j hE]

/-- on stage `j` the process reads the correction family only at joins `≤ j`. -/
theorem stageData_causal (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c c' : StageCorr l (GridSpace (Site l) n Ωs) κ) (hcell : c.cell = c'.cell) (k : ℕ → ℕ)
    (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (j i : ℕ) (hi : k j ≤ i)
    (hi' : i < k (j + 1)) (h : ∀ j' ≤ j, c.V j' ω = c'.V j' ω ∧ c.Φ j' ω = c'.Φ j' ω) :
    stageData E 𝔪 𝔟 ρ m g c k ω i = stageData E 𝔪 𝔟 ρ m g c' k ω i := by
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hi)
  have hlj := lastJoin_eq hk hi hi'
  have hE : ∀ j' ≤ j, stageCorrE c j' ω = stageCorrE c' j' ω := fun j' hj' =>
    stageCorrE_congr c c' hcell j' ω (h j' hj').1 (h j' hj').2
  have hR := (stagePre_causal E 𝔪 𝔟 ρ m g c c' hcell k ω j
    fun j' hj' => h j' hj'.le).1
  have hB := stageBase_congr m.im c c' ω (j + 1) fun j' hj' => hE j' (Nat.lt_succ_iff.1 hj')
  simp only [stageData, stageRoot, hk0, ↓reduceIte, hlj, hR, hB,
    stagePost_congr E 𝔪 𝔟 m g c c' k ω j _ hE]

/-- at a join the corrected state is the continued state of Proposition 9 applied to the
incoming state, when the incoming root exists and the fixed point is unique in the `t_*`-ball. -/
theorem stageData_join (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type*}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (hpre : (stagePreRoot E 𝔪 𝔟 ρ m g c k ω j).isSome)
    (hok : JumpOk (stagePre E 𝔪 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟)) :
    stageData E 𝔪 𝔟 ρ m g c k ω (k j) =
      jumpState (stagePre E 𝔪 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟) := by
  have hk0 : ¬ k j < k 0 := not_lt.2 (hk.monotone (Nat.zero_le j))
  have hlj := lastJoin_eq hk le_rfl (hk (Nat.lt_add_one j))
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hpre
  have hroot := stagePreRoot_root (𝔟 := 𝔟) (ρ := ρ) (c := c) hk j hν
  have hpre' : stagePre E 𝔪 𝔟 ρ m g c k ω j = baseData (stageBase m.im c ω j) E (1 / 𝔪) m.im
      (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j)) ν := by
    simp only [stagePre, stagePreOf, hν, Option.getD_some]
  have hpost : stagePost E 𝔪 𝔟 m g c k ω j (some ν) = some (fun x => (m.im : ℂ) *
      (jumpState (stagePre E 𝔪 𝔟 ρ m g c k ω j) (stageCorrE c j ω) (tStar 𝔟)).ν x) := by
    have hok' : JumpOk (stagePreOf E 𝔪 m g c k ω j (some ν)) (stageCorrE c j ω) (tStar 𝔟) := by
      rwa [stagePre, hν] at hok
    simp only [stagePost, Option.bind_some, hok', ↓reduceIte, stagePre, hν]
  simp only [stageData, stageRoot, hk0, ↓reduceIte, hlj, Nat.sub_self, baseRun, hν, hpost,
    Option.getD_some, stageBase_succ]
  rw [hpre'] at hok ⊢
  exact baseData_jump _ (stageBase_im m.im c ω j) _ E (1 / 𝔪) m.im _ (one_div_pos.2 h𝔪) hY _ ν
    hroot hok

end ProcessPins

end Anderson2D.Stage
