module

public import Anderson2D.Flow.Entrance
public import Anderson2D.Flow.BaseRoot
public import Anderson2D.Flow.BaseContinuation
public import Anderson2D.Flow.MassMaximal
public import Anderson2D.SiteTest.Weights
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# The frozen run and the common stop of the continuation

The first violating index, the frozen run from a node with a base matrix `H₀` that is a function
of the history, its guard, states and derivative caps, the grid size conditions, the conditional
failure bound, the generator and bracket of a state functional, and the common stop of §9.1.3
as a stopping index.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Probe

noncomputable section

namespace Anderson2D.Flow

section Stop

open scoped Classical in
/-- The first index `j ≤ jmax` at which `bad j` holds, and `jmax` if there is none. -/
def firstBad {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) : ℕ :=
  sInf ({j | j ≤ jmax ∧ bad j ω} ∪ {jmax})

/-- `firstBad ≤ j` iff `jmax ≤ j` or a violation occurs at an index `≤ min(j, jmax)`. -/
theorem firstBad_le_iff {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) (j : ℕ) :
    firstBad bad jmax ω ≤ j ↔ jmax ≤ j ∨ ∃ i ≤ j, i ≤ jmax ∧ bad i ω := by
  classical
  have hne : ({j | j ≤ jmax ∧ bad j ω} ∪ {jmax} : Set ℕ).Nonempty := ⟨jmax, Or.inr rfl⟩
  constructor
  · intro h
    have hmem := Nat.sInf_mem hne
    rcases hmem with hm | hm
    · exact Or.inr ⟨_, h, hm.1, hm.2⟩
    · left
      rw [Set.mem_singleton_iff] at hm
      unfold firstBad at h
      omega
  · rintro (h | ⟨i, hij, hi, hb⟩)
    · exact (Nat.sInf_le (Or.inr rfl)).trans h
    · exact (Nat.sInf_le (Or.inl ⟨hi, hb⟩)).trans hij

/-- `firstBad ≤ jmax`. -/
theorem firstBad_le {Ω : Type*} (bad : ℕ → Ω → Prop) (jmax : ℕ) (ω : Ω) :
    firstBad bad jmax ω ≤ jmax :=
  (firstBad_le_iff bad jmax ω jmax).2 (Or.inl le_rfl)

/-- The first violating index is a stopping index for a monotone filtration when each
violation event `{bad j}` is measurable at `k₀ + j`. -/
theorem firstBad_measurable {Ω : Type*} (F : ℕ → MeasurableSpace Ω) (hF : Monotone F)
    (bad : ℕ → Ω → Prop) (jmax k₀ : ℕ) (hbad : ∀ j, MeasurableSet[F (k₀ + j)] {ω | bad j ω})
    (j : ℕ) : MeasurableSet[F (k₀ + j)] {ω | firstBad bad jmax ω ≤ j} := by
  have hset : {ω | firstBad bad jmax ω ≤ j} =
      {ω | jmax ≤ j} ∪ ⋃ i ∈ Finset.range (j + 1), ({ω | i ≤ jmax} ∩ {ω | bad i ω}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstBad_le_iff, Set.mem_union, Set.mem_iUnion,
      Finset.mem_range, Set.mem_inter_iff, exists_prop]
    constructor
    · rintro (h | ⟨i, hij, hi, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, hi, hb⟩
    · rintro (h | ⟨i, hij, hi, hb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, hi, hb⟩
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.const _) (Finset.measurableSet_biUnion _ fun i hi => ?_)
  refine (MeasurableSet.const _).inter ?_
  exact hF (by have := Finset.mem_range.1 hi; omega) _ (hbad i)

end Stop

/-! ## The frozen run, the generator and the conditional failure -/

section Run

/-- The guard parameters of a run: gap `q`, `J₀ ≤ J`, `𝒜`, `K_V` and `I₄₀ ≤ K₄₀`. -/
structure GuardPar where
  /-- The analytic stop `q`. -/
  q : ℝ
  /-- The bound on `J₀`. -/
  J : ℝ
  /-- The amplitude `𝒜`. -/
  Ac : ℝ
  /-- The mass constant `K_V`. -/
  KV : ℝ
  /-- The bound on `I₄₀`. -/
  K40 : ℝ

/-- A frozen run on the grid from node `k₀`: energy `E`, `γ = 1/𝔪`, the guard of order 40 at
`gp`, truncation level `x`, start `z₀` and base matrix `H₀`, both functions of the history. -/
structure Run (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type) where
  /-- The energy. -/
  E : ℝ
  /-- `γ = 1/𝔪`. -/
  γ : ℝ
  /-- The guard parameters. -/
  gp : GuardPar
  /-- The grid. -/
  g : GridNodes n
  /-- The truncation level. -/
  x : ℝ
  /-- The start node. -/
  k₀ : ℕ
  /-- The start potential. -/
  z₀ : GridSpace (Site l) n Ωs → Site l → ℝ
  /-- The base matrix `H₀`. -/
  H0 : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ

namespace Run

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  (r : Run l n Ωs)

/-- The guard of the run on the history `ω`: the §5 guard at order 40 for `H₀(ω) + diag Z` with
field cap `V = L²`. -/
def guard (ω : GridSpace (Site l) n Ωs) : ℕ → Set (Site l → ℝ) :=
  respGuardSet' (r.H0 ω) r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g

/-- The frozen state (alive, potential) at relative index `j`. -/
def st (ω : GridSpace (Site l) n Ωs) (j : ℕ) : Bool × (Site l → ℝ) :=
  frozenSeq r.g r.γ (r.guard ω) r.x r.k₀ r.z₀ ω j

/-- The node time `s_{k₀+j}`. -/
def t (j : ℕ) : ℝ := gridTime r.g (r.k₀ + j)

/-- The state data at relative index `j`. -/
def dat (ω : GridSpace (Site l) n Ωs) (j : ℕ) : RespData l :=
  stateData' (r.H0 ω) r.E r.γ ((r.st ω j).2, r.t j)

/-- The base matrix is a real symmetric function of the history at `k₀`. -/
def BaseOK : Prop :=
  Measurable[gridPast r.k₀] r.H0 ∧ ∀ ω, RealSym (r.H0 ω)

/-- `τ` is a stopping index of the run: `{τ ≤ j} ∈ ℱ_{k₀+j}` and `k₀ + τ ≤ n`. -/
def IsStop (τ : GridSpace (Site l) n Ωs → ℕ) : Prop :=
  (∀ j, MeasurableSet[gridPast (r.k₀ + j)] {ω | τ ω ≤ j}) ∧ ∀ ω, r.k₀ + τ ω ≤ n

/-- Alive and inside the guard at every relative index `j < τ`. -/
def AliveBefore (τ : GridSpace (Site l) n Ωs → ℕ) : Prop :=
  ∀ ω j, j < τ ω → (r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j)

/-- Polynomial derivative caps of a functional `F(H₀, s, Z)` on the step balls of the guard
(orders 1–3 in `Z`), with second-order time regularity, as in `resp_massMaximal`. -/
def DerivCap (Ng AF : ℝ) (F : Matrix (Site l) (Site l) ℂ → ℝ → (Site l → ℝ) → ℝ) : Prop :=
  ∀ ω k, ∀ Z ∈ r.guard ω k,
    (∀ Z' ∈ Metric.closedBall Z (Real.sqrt (r.g.stepVarN r.γ k) * r.x),
      ContDiffAt ℝ 3 (F (r.H0 ω) (gridTime r.g (k + 1))) Z' ∧
        ∀ i ∈ Finset.Icc 1 3,
          ‖iteratedFDeriv ℝ i (F (r.H0 ω) (gridTime r.g (k + 1))) Z'‖ ≤ Ng ^ AF) ∧
    |F (r.H0 ω) (gridTime r.g (k + 1)) Z - F (r.H0 ω) (gridTime r.g k) Z -
        (gridTime r.g (k + 1) - gridTime r.g k) *
          deriv (fun s => F (r.H0 ω) s Z) (gridTime r.g k)| ≤
      Ng ^ AF * (gridTime r.g (k + 1) - gridTime r.g k) ^ 2 ∧
    |laplacianAt (F (r.H0 ω) (gridTime r.g (k + 1))) Z -
        laplacianAt (F (r.H0 ω) (gridTime r.g k)) Z| ≤
      Ng ^ AF * (gridTime r.g (k + 1) - gridTime r.g k)

end Run

variable {l : ℕ} [NeZero l]

/-- Size conditions on the grid (S1): `γ ∈ (0, 1]`, `𝔪 ≤ V ≤ N_g`, `N₀ ≤ N_g`, mesh
`N_g^{−(2A_F+36)}`, and `x` between the truncation level at `max(D + 2, A_F + 4)` and `√N_g`. -/
def GridSizes {n : ℕ} (l : ℕ) [NeZero l] (γ : ℝ) (g : GridNodes n) (Ng x N0 AF D : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ 1 / γ ≤ (l : ℝ) ^ 2 ∧ N0 ≤ Ng ∧ (l : ℝ) ^ 2 ≤ Ng ∧
    g.MeshCond Ng (2 * AF + 36) ∧ 1 ≤ x ∧
    truncCap (Fintype.card (Site l)) n Ng (max (D + 2) (AF + 4)) ≤ x ∧ x ^ 2 ≤ Ng

/-- The conditional failure bound `P(A ∩ bad) ≤ V^{−D}P(A)`, `V = L²`. -/
def CondFail (l : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A bad : Set Ω) (D : ℝ) :
    Prop :=
  μ (A ∩ bad) ≤ ENNReal.ofReal (((l : ℝ) ^ 2) ^ (-D)) * μ A

/-- A state functional `Φ` along `(s, Z) ↦ stateData' H₀ E γ (Z, s)`. -/
def fOf (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ) (s : ℝ)
    (Z : Site l → ℝ) : ℝ :=
  Φ (stateData' H0 E γ (Z, s))

/-- The generator `∂_s + (β_s/2)Δ_Z` of `dZ = √β_s dW` applied to `Φ` at `(Z, s)`. -/
def genAt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ) (Z : Site l → ℝ)
    (s : ℝ) : ℝ :=
  deriv (fun t => fOf H0 E γ Φ t Z) s + remVar γ s / 2 * laplacianAt (fOf H0 E γ Φ s) Z

/-- The bracket rate `β_s|∇_ZΦ|²` at `(Z, s)`. -/
def bracketAt (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (Φ : RespData l → ℝ) (Z : Site l → ℝ)
    (s : ℝ) : ℝ :=
  remVar γ s * ∑ x, (fderiv ℝ (fOf H0 E γ Φ s) Z (Pi.single x 1)) ^ 2

/-- The violation event of the common stop at relative index `j` (§9.1.3): dead,
outside the guard, a node test (a), (b), (e) fails, (6.1) with tolerance `η₀` fails against an
earlier node, or the window comparison (7.18) fails against an earlier node within `wlen`. -/
def commonBad {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l) (C₀ η₀ wlen : ℝ)
    (low : Finset ℕ) (Hc Hp : ℕ → ℝ) (env : ℝ → ℝ) (j : ℕ) (ω : GridSpace (Site l) n Ωs) :
    Prop :=
  ¬ ((r.st ω j).1 = true ∧ (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) ∧
    NodeTests sc (r.dat ω j) (r.t j) (r.t 0) (Gs j) C₀ low Hc Hp (env (r.t j)) ∧
    (∀ j' ≤ j, MassPair (r.dat ω j') (r.dat ω j) (r.t j') (r.t j) η₀) ∧
    ∀ j' ≤ j, r.t j - r.t j' ≤ wlen → WindowComp sc (r.dat ω j') (r.dat ω j) (r.t j') (r.t j))

end Run

/-! ## Measurability of the tests of the common stop -/

section Meas

variable {l : ℕ} [NeZero l]

section State

variable {α : Type*} [MeasurableSpace α]

/-- A predicate closed in a separable variable and measurable at each value of it stays
measurable under the universal quantifier. -/
private theorem stopRun_forall {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.SeparableSpace X] {P : α → X → Prop} (hc : ∀ a, IsClosed {x | P a x})
    (hm : ∀ x, Measurable fun a => P a x) : Measurable fun a => ∀ x, P a x := by
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense X
  have hset : {a | ∀ x, P a x} = ⋂ x ∈ s, {a | P a x} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x _ => h x, fun h x => ?_⟩
    have hcl : closure s ⊆ {x | P a x} := (hc a).closure_subset_iff.2 fun y hy => h y hy
    exact hcl (hd.closure_eq ▸ Set.mem_univ x)
  rw [← measurableSet_setOfPred, hset]
  exact MeasurableSet.biInter hs fun x _ => measurableSet_setOfPred.2 (hm x)

/-- `‖·‖_{p,c}` with `p > 0` is continuous along a continuous family of vectors. -/
private theorem stopRun_wNorm_cont {X : Type*} [TopologicalSpace X] {p : ℝ} (hp : 0 < p)
    (c : Site l → ℝ) {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => wNorm p c (f x) := by
  unfold wNorm
  refine (Real.continuous_rpow_const (by positivity)).comp
    (continuous_finsetSum _ fun a _ => continuous_const.mul
      ((Real.continuous_rpow_const hp.le).comp (continuous_norm.comp
        ((continuous_apply a).comp hf))))

/-- `‖·‖_{p,c}` is measurable in the masses and the vector. -/
private theorem stopRun_wNorm_meas (p : ℝ) {c : α → Site l → ℝ} (hc : ∀ y, Measurable fun a => c a y)
    {f : α → Site l → ℂ} (hf : ∀ y, Measurable fun a => f a y) :
    Measurable fun a => wNorm p (c a) (f a) := by
  unfold wNorm
  fun_prop

omit [NeZero l] in
/-- The restriction `P_B` is continuous. -/
private theorem stopRun_restrict_cont (B : Finset (Site l)) :
    Continuous fun x : Site l → ℂ => restrictTo B x := by
  refine continuous_pi fun y => ?_
  unfold restrictTo
  split_ifs
  · exact continuous_apply y
  · exact continuous_const

/-- `x ↦ Sx` is continuous. -/
private theorem stopRun_mulVec_cont (S : Matrix (Site l) (Site l) ℂ) {X : Type*} [TopologicalSpace X]
    {f : X → Site l → ℂ} (hf : Continuous f) : Continuous fun x => S *ᵥ f x :=
  continuous_const.matrix_mulVec hf

/-- Each coordinate of `S(a)x` is measurable in `a` for a measurable matrix `S`. -/
private theorem stopRun_mulVec_meas {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S)
    (v : Site l → ℂ) (y : Site l) : Measurable fun a => (S a *ᵥ v) y := by
  simp only [Matrix.mulVec, dotProduct]
  have := fun z => hS.eval_matrix (i := y) (j := z)
  fun_prop

/-- `b_* > 0`. -/
private theorem stopRun_bStar_pos : 0 < bStar := by
  unfold bStar dExp
  norm_num

/-- `Λ_s` is continuous along a continuous family of vectors. -/
private theorem stopRun_lam_cont (sc : Schedule) (c : Site l → ℝ) (s : ℝ) {X : Type*}
    [TopologicalSpace X] {f : X → Site l → ℂ} (hf : Continuous f) :
    Continuous fun x => sc.Lam c s (f x) := by
  have h1 := stopRun_wNorm_cont stopRun_bStar_pos c hf
  have h2 := stopRun_wNorm_cont (p := 4 / 3) (by norm_num) c hf
  show Continuous fun x => wNorm bStar c (f x) + sc.A s ^ (-dExp) * wNorm (4 / 3) c (f x)
  exact h1.add (continuous_const.mul h2)

/-- `Λ_s(x)` is measurable in the masses. -/
private theorem stopRun_lam_meas (sc : Schedule) (s : ℝ) {c : α → Site l → ℝ}
    (hc : ∀ y, Measurable fun a => c a y) (v : Site l → ℂ) :
    Measurable fun a => sc.Lam (c a) s v := by
  have h1 := stopRun_wNorm_meas bStar hc (f := fun _ => v) fun _ => measurable_const
  have h2 := stopRun_wNorm_meas (4 / 3) hc (f := fun _ => v) fun _ => measurable_const
  show Measurable fun a => wNorm bStar (c a) v + sc.A s ^ (-dExp) * wNorm (4 / 3) (c a) v
  exact h1.add (measurable_const.mul h2)


variable {D : α → RespData l}

/-- The masses `c_x` of a measurable state are measurable. -/
private theorem stopRun_meas_mass (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x : Site l) :
    Measurable fun a => (D a).mass x := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  simp only [RespData.mass, RespData.h, RespData.y]
  fun_prop

/-- The matrix `C` of a measurable state is measurable. -/
private theorem stopRun_meas_C (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => (D a).C := by
  obtain ⟨hm, hβ, hG, hν⟩ := hD
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [RespData.C, RespData.y, Matrix.of_apply]
  have := hG.eval_matrix (i := x) (j := z)
  fun_prop

/-- The matrix `C*` of a measurable state is measurable. -/
private theorem stopRun_meas_CH (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => (D a).Cᴴ := by
  have hC := stopRun_meas_C hD
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [Matrix.conjTranspose_apply]
  exact continuous_star.measurable.comp hC.eval_matrix

/-- The scaled distances `ρ_xz` of a measurable state are measurable. -/
private theorem stopRun_meas_rho (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (x z : Site l) :
    Measurable fun a => (D a).rho x z := by
  obtain ⟨hm, hβ, -, -⟩ := hD
  simp only [RespData.rho, RespData.h]
  fun_prop

/-- The moments `J_k` of a measurable state are measurable. -/
private theorem stopRun_meas_J (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (k : ℕ) :
    Measurable fun a => (D a).J k := by
  have hC := stopRun_meas_C hD
  have hρ := stopRun_meas_rho hD
  have hc := stopRun_meas_mass hD
  obtain ⟨hm, -, -, -⟩ := hD
  simp only [RespData.J, RespData.D]
  refine Measurable.iSup fun x => ?_
  have := fun z => hC.eval_matrix (i := x) (j := z)
  have := hρ x
  fun_prop

/-- The distances `ρ_{xB}` of a measurable state are measurable. -/
private theorem stopRun_meas_rhoSet (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (B : Finset (Site l)) (x : Site l) :
    Measurable fun a => rhoSet (D a) B x := by
  unfold rhoSet
  by_cases hB : B.Nonempty
  · simp only [hB, ↓reduceDIte]
    have e : (fun a => B.inf' hB ((D a).rho x)) = B.inf' hB (fun b a => (D a).rho x b) := by
      funext a
      rw [Finset.inf'_apply]
    rw [e]
    exact Finset.inf'_induction hB _ (p := Measurable) (fun f hf g hg => hf.inf hg)
      fun b _ => stopRun_meas_rho hD x b
  · simp only [hB, ↓reduceDIte]
    exact measurable_const

/-- The bounds of (7.1)–(7.2) for one matrix `S` are measurable in a measurable state. -/
private theorem stopRun_meas_matS (sc : Schedule) (s : ℝ) (G : Spatial.CellGrid l)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S) :
    Measurable fun a =>
      (∀ x, wNorm 4 (D a).mass (S a *ᵥ x) ≤ sc.A s ^ 2 * wNorm (4 / 3) (D a).mass x) ∧
      ∀ (I : Fin G.k₁ × Fin G.k₂) (x : Site l → ℂ), ∀ m ∈ sc.orders,
        wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) (cellSet G I) y) ^ m : ℝ) *
          (S a *ᵥ restrictTo (cellSet G I) x) y) ≤
        sc.Lfun s * sc.Lam (D a).mass s (restrictTo (cellSet G I) x) := by
  have hc := stopRun_meas_mass hD
  refine Measurable.and (stopRun_forall (fun a => isClosed_le ?_ ?_) fun x => ?_)
    (Measurable.forall fun I => stopRun_forall (fun a => ?_) fun x => ?_)
  · exact stopRun_wNorm_cont (by norm_num) _ (stopRun_mulVec_cont _ continuous_id)
  · exact continuous_const.mul (stopRun_wNorm_cont (by norm_num) _ continuous_id)
  · exact measurableSet_setOfPred.1 (measurableSet_le
      (stopRun_wNorm_meas _ hc (stopRun_mulVec_meas hS x))
      (measurable_const.mul (stopRun_wNorm_meas _ hc (f := fun _ => x) fun _ => measurable_const)))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le
      (stopRun_wNorm_cont (by norm_num) _ (continuous_pi fun y => continuous_const.mul
        ((continuous_apply y).comp (stopRun_mulVec_cont _ (stopRun_restrict_cont _)))))
      (continuous_const.mul (stopRun_lam_cont _ _ _ (stopRun_restrict_cont _)))
  · refine Measurable.forall fun m => Measurable.forall fun _ =>
      measurableSet_setOfPred.1 (measurableSet_le ?_ ?_)
    · refine stopRun_wNorm_meas _ hc fun y => ?_
      have h1 := stopRun_meas_rhoSet hD (cellSet G I) y
      have h2 := stopRun_mulVec_meas hS (restrictTo (cellSet G I) x) y
      fun_prop
    · exact measurable_const.mul (stopRun_lam_meas _ _ hc _)

/-- A statement for `S ∈ {A, B}` is the conjunction of the two cases. -/
private theorem stopRun_pair_iff {β : Type*} {A B : β} (R : β → Prop) :
    (∀ S ∈ ({A, B} : Set β), R S) ↔ R A ∧ R B := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]

/-- `MatrixBounds` is measurable in a measurable state. -/
private theorem stopRun_meas_matrixBounds (sc : Schedule) (s : ℝ) (G : Spatial.CellGrid l)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => MatrixBounds sc (D a) s G := by
  unfold MatrixBounds
  simp only [stopRun_pair_iff]
  exact (Measurable.forall fun m => Measurable.forall fun _ => measurableSet_setOfPred.1
    (measurableSet_le (measurable_const.mul (stopRun_meas_J hD _)) measurable_const)).and
    ((stopRun_meas_matS sc s G hD (stopRun_meas_C hD)).and
      (stopRun_meas_matS sc s G hD (stopRun_meas_CH hD)))


omit [NeZero l] in
/-- A statement for all vectors supported in `B` is the statement for all `P_B x`. -/
private theorem stopRun_supp_iff (B : Finset (Site l)) (Q : (Site l → ℂ) → Prop) :
    (∀ x : Site l → ℂ, (∀ c ∉ B, x c = 0) → Q x) ↔ ∀ x, Q (restrictTo B x) := by
  refine ⟨fun h x => h _ fun c hc => by simp [restrictTo, hc], fun h x hx => ?_⟩
  have e : restrictTo B x = x := by
    funext c
    unfold restrictTo
    split_ifs with hc
    · rfl
    · exact (hx c hc).symm
  simpa [e] using h x

/-- The local tests (7.17) on one rectangle for two matrices are measurable in a measurable
state. -/
private theorem stopRun_meas_locS (sc : Schedule) (s θ : ℝ) (B : Finset (Site l))
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) {S S' : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S)
    (hS' : Measurable S') :
    Measurable fun a => ∀ x : Site l → ℂ,
      (wNorm 4 (D a).mass (S a *ᵥ restrictTo B x) ≤
          θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x) ∧
        ∀ m ∈ sc.orders, wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) B y) ^ m : ℝ) *
          (S a *ᵥ restrictTo B x) y) ≤ θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x)) ∧
      (wNorm 4 (D a).mass (S' a *ᵥ restrictTo B x) ≤
          θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x) ∧
        ∀ m ∈ sc.orders, wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) B y) ^ m : ℝ) *
          (S' a *ᵥ restrictTo B x) y) ≤ θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x)) := by
  have hc := stopRun_meas_mass hD
  have hcl : ∀ (M : Matrix (Site l) (Site l) ℂ) (c : Site l → ℝ) (w : Site l → ℝ),
      IsClosed {x : Site l → ℂ | wNorm 4 c (M *ᵥ restrictTo B x) ≤
          θ * sc.Lfun s * sc.Lam c s (restrictTo B x) ∧
        ∀ m ∈ sc.orders, wNorm 4 c (fun y => ((sc.dw m s * w y) ^ m : ℝ) *
          (M *ᵥ restrictTo B x) y) ≤ θ * sc.Lfun s * sc.Lam c s (restrictTo B x)} := by
    intro M c w
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le (stopRun_wNorm_cont (by norm_num) _
        (stopRun_mulVec_cont _ (stopRun_restrict_cont _)))
        (continuous_const.mul (stopRun_lam_cont _ _ _ (stopRun_restrict_cont _)))).inter
      (isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_le
        (stopRun_wNorm_cont (by norm_num) _ (continuous_pi fun y => continuous_const.mul
          ((continuous_apply y).comp (stopRun_mulVec_cont _ (stopRun_restrict_cont _)))))
        (continuous_const.mul (stopRun_lam_cont _ _ _ (stopRun_restrict_cont _))))
  have hm : ∀ {M : α → Matrix (Site l) (Site l) ℂ}, Measurable M → ∀ x : Site l → ℂ,
      Measurable fun a => wNorm 4 (D a).mass (M a *ᵥ restrictTo B x) ≤
          θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x) ∧
        ∀ m ∈ sc.orders, wNorm 4 (D a).mass (fun y => ((sc.dw m s * rhoSet (D a) B y) ^ m : ℝ) *
          (M a *ᵥ restrictTo B x) y) ≤ θ * sc.Lfun s * sc.Lam (D a).mass s (restrictTo B x) := by
    intro M hM x
    refine (measurableSet_setOfPred.1 (measurableSet_le
      (stopRun_wNorm_meas _ hc (stopRun_mulVec_meas hM _))
      (measurable_const.mul (stopRun_lam_meas _ _ hc _)))).and
      (Measurable.forall fun m => Measurable.forall fun _ =>
        measurableSet_setOfPred.1 (measurableSet_le ?_ (measurable_const.mul
          (stopRun_lam_meas _ _ hc _))))
    refine stopRun_wNorm_meas _ hc fun y => ?_
    have h1 := stopRun_meas_rhoSet hD B y
    have h2 := stopRun_mulVec_meas hM (restrictTo B x) y
    fun_prop
  refine stopRun_forall (fun a => ?_) fun x => (hm hS x).and (hm hS' x)
  rw [Set.ofPred_and]
  exact (hcl (S a) (D a).mass (rhoSet (D a) B)).inter (hcl (S' a) (D a).mass (rhoSet (D a) B))

/-- `LocalTests` is measurable in a measurable state. -/
private theorem stopRun_meas_localTests (sc : Schedule) (s C₀ θ : ℝ)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => LocalTests sc (D a) s C₀ θ := by
  unfold LocalTests
  refine Measurable.forall fun B => measurable_const.imp (Measurable.imp ?_ ?_)
  · refine Measurable.forall fun x => Measurable.forall fun _ => Measurable.forall fun z =>
      Measurable.forall fun _ => measurableSet_setOfPred.1 (measurableSet_le
        (stopRun_meas_rho hD x z) measurable_const)
  · simp only [stopRun_supp_iff B, stopRun_pair_iff]
    exact stopRun_meas_locS sc s θ B hD (stopRun_meas_C hD) (stopRun_meas_CH hD)

/-- `NodeTests` is measurable in a measurable state. -/
private theorem stopRun_meas_nodeTests (sc : Schedule) (s i : ℝ) (G : Spatial.CellGrid l)
    (C₀ : ℝ) (low : Finset ℕ) (Hc Hp : ℕ → ℝ) (env : ℝ)
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => NodeTests sc (D a) s i G C₀ low Hc Hp env := by
  unfold NodeTests
  refine (Measurable.forall fun j => Measurable.forall fun _ => measurableSet_setOfPred.1
    (measurableSet_le (stopRun_meas_J hD j) measurable_const)).and
    ((stopRun_meas_matrixBounds sc s G hD).and ((stopRun_meas_localTests sc s C₀ 1 hD).and
      (Measurable.forall fun x => ?_)))
  obtain ⟨-, -, -, hν⟩ := hD
  simp only [RespData.y]
  fun_prop

/-- (6.1) between two measurable states is measurable. -/
private theorem stopRun_meas_massPair {D' : α → RespData l}
    (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν))
    (hD' : Measurable (fun a => (D' a).m) ∧
      Measurable (fun a => (D' a).β) ∧ Measurable (fun a => (D' a).G) ∧
      Measurable (fun a => (D' a).ν)) (v u η : ℝ) :
    Measurable fun a => MassPair (D a) (D' a) v u η := by
  have hc := stopRun_meas_mass hD
  have hc' := stopRun_meas_mass hD'
  unfold MassPair
  fun_prop

/-- The window comparison (7.18) between two measurable fields is measurable. -/
private theorem stopRun_meas_windowComp (sc : Schedule) {D' : α → RespData l}
    (hν : Measurable (fun a => (D a).ν)) (hν' : Measurable (fun a => (D' a).ν)) (a₀ s : ℝ) :
    Measurable fun a => WindowComp sc (D a) (D' a) a₀ s := by
  unfold WindowComp
  simp only [RespData.y]
  fun_prop

/-- The moments `I_k` of a measurable state are measurable. -/
private theorem stopRun_meas_I (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) (k : ℕ) :
    Measurable fun a => (D a).I k := by
  have hC := stopRun_meas_C hD
  have hρ := stopRun_meas_rho hD
  have hc := stopRun_meas_mass hD
  obtain ⟨hm, -, -, -⟩ := hD
  simp only [RespData.I, RespData.D]
  refine Measurable.iSup fun x => ?_
  have := fun z => hC.eval_matrix (i := x) (j := z)
  have := hρ x
  fun_prop

/-- `‖M‖_{2→2} ≤ t` is measurable for a measurable matrix `M`. -/
private theorem stopRun_meas_opNorm {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M)
    (t : ℝ) : Measurable fun a => OpNormLe (M a) t := by
  unfold OpNormLe
  refine stopRun_forall (fun a => isClosed_le ?_ ?_) fun x => ?_
  · have := stopRun_mulVec_cont (M a) (continuous_id (X := Site l → ℂ))
    fun_prop
  · fun_prop
  · have := stopRun_mulVec_meas hM x
    fun_prop

/-- `‖S‖_{4/3,c→4,c} ≤ K` is measurable in a measurable state. -/
private theorem stopRun_meas_glob (K : ℝ) (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) {S : α → Matrix (Site l) (Site l) ℂ} (hS : Measurable S) :
    Measurable fun a => ∀ x, wNorm 4 (D a).mass (S a *ᵥ x) ≤ K * wNorm (4 / 3) (D a).mass x := by
  have hc := stopRun_meas_mass hD
  refine stopRun_forall (fun a => isClosed_le ?_ ?_) fun x => ?_
  · exact stopRun_wNorm_cont (by norm_num) _ (stopRun_mulVec_cont _ continuous_id)
  · exact continuous_const.mul (stopRun_wNorm_cont (by norm_num) _ continuous_id)
  · exact measurableSet_setOfPred.1 (measurableSet_le
      (stopRun_wNorm_meas _ hc (stopRun_mulVec_meas hS x))
      (measurable_const.mul (stopRun_wNorm_meas _ hc (f := fun _ => x) fun _ => measurable_const)))

/-- The ball-mass step function `R ↦ ∑_b [ρ_b ≤ R] c_b − K R²` is positive at some `R ≥ 1`
only if it is positive at a rational `R ≥ 1`. -/
private theorem stopRun_rat_iff (ρ c : Site l → ℝ) (K : ℝ) :
    (∀ R : ℝ, 1 ≤ R → ∑ b, (if ρ b ≤ R then c b else 0) ≤ K * R ^ 2) ↔
      ∀ R : ℚ, 1 ≤ (R : ℝ) → ∑ b, (if ρ b ≤ R then c b else 0) ≤ K * (R : ℝ) ^ 2 := by
  refine ⟨fun h R hR => h R hR, fun h R₀ hR₀ => le_of_not_gt fun hlt => ?_⟩
  have hev : ∀ b, ∀ᶠ R in nhdsWithin R₀ (Set.Ici R₀),
      (if ρ b ≤ R then c b else 0) = if ρ b ≤ R₀ then c b else 0 := by
    intro b
    rcases le_or_gt (ρ b) R₀ with hb | hb
    · filter_upwards [self_mem_nhdsWithin] with R hR
      simp only [hb, hb.trans hR, ↓reduceIte]
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb)] with R hR
      simp only [not_le.2 hR, not_le.2 hb, ↓reduceIte]
  have hsum : ∀ᶠ R in nhdsWithin R₀ (Set.Ici R₀),
      ∑ b, (if ρ b ≤ R then c b else 0) = ∑ b, (if ρ b ≤ R₀ then c b else 0) := by
    filter_upwards [Filter.eventually_all.2 hev] with R hR
    exact Finset.sum_congr rfl fun b _ => hR b
  have hK : ∀ᶠ R in nhdsWithin R₀ (Set.Ici R₀),
      K * R ^ 2 < ∑ b, (if ρ b ≤ R₀ then c b else 0) :=
    nhdsWithin_le_nhds ((continuous_const.mul (continuous_pow 2)).continuousAt.eventually
      (gt_mem_nhds hlt))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (hsum.and hK)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu
  obtain ⟨e1, e2⟩ := hsub ⟨hq1.le, hq2⟩
  have := h q (hR₀.trans hq1.le)
  rw [e1] at this
  linarith

/-- The mass cap `c(B_{Rℓ}(x)) ≤ K_V R²` for all `R ≥ 1` is measurable in a measurable state. -/
private theorem stopRun_meas_massCap (KV : ℝ) (hD : Measurable (fun a => (D a).m) ∧
      Measurable (fun a => (D a).β) ∧ Measurable (fun a => (D a).G) ∧
      Measurable (fun a => (D a).ν)) :
    Measurable fun a => ∀ x, ∀ R : ℝ, 1 ≤ R →
      ∑ b, (if (D a).rho x b ≤ R then (D a).mass b else 0) ≤ KV * R ^ 2 := by
  have hc := stopRun_meas_mass hD
  have hρ := stopRun_meas_rho hD
  simp only [stopRun_rat_iff]
  refine Measurable.forall fun x => Measurable.forall fun R => measurable_const.imp ?_
  refine measurableSet_setOfPred.1 (measurableSet_le (Finset.measurable_sum _ fun b _ => ?_)
    measurable_const)
  exact Measurable.ite (measurableSet_le (hρ x b) measurable_const) (hc b) measurable_const

end State

/-- A state is in the root domain iff the root field there is a positive root with an analytic
gap below a rational `q < 1`. -/
private theorem stopRun_domain_iff (H : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) :
    p ∈ rootDomain' H E γ ↔
      IsPositiveRoot (respHam' H p.1) E (remVar γ p.2) (rootField' H E γ p) ∧
        ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < 1 ∧
          AnalyticGap (analyticQ (stateG' H E γ p) (remVar γ p.2)) q := by
  constructor
  · intro h
    have e : rootField' H E γ p = h.choose := by
      unfold rootField'
      exact dite_eq_left_of_eq_true (eq_true h)
    obtain ⟨q, hpos, hq0, hq1, hgap⟩ := h.choose_spec
    obtain ⟨q', hq', hq'1⟩ := exists_rat_btwn hq1
    refine ⟨e ▸ hpos, q', hq0.trans hq'.le, hq'1, fun v => ?_⟩
    have hv := hgap v
    have hsum : 0 ≤ ∑ x, ‖v x‖ ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hle : q ^ 2 ≤ (q' : ℝ) ^ 2 := pow_le_pow_left₀ hq0 hq'.le 2
    unfold stateG'
    rw [e]
    exact hv.trans (mul_le_mul_of_nonneg_right hle hsum)
  · rintro ⟨hpos, q, hq0, hq1, hgap⟩
    exact ⟨rootField' H E γ p, q, hpos, hq0, hq1, hgap⟩

/-- The §5 guard at order `kI` for `H₀ + diag Z` is jointly measurable in the real symmetric base
matrix `H₀` and the potential `Z`, for `γ > 0` (§9.1.3: the tests are measurable). -/
theorem stopRun_guard_measurable {n : ℕ} (E γ : ℝ) (hγ : 0 < γ) (q J Ac KV KI V : ℝ) (kI : ℕ)
    (g : GridNodes n) (k : ℕ) :
    MeasurableSet {p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      p.2 ∈ respGuardSet' p.1.1 E γ q J Ac KV KI V kI g k} := by
  obtain ⟨-, hroot, hG⟩ := rootField_smooth' (l := l) E γ hγ
  have hφ : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      (p.1, (p.2, gridTime g k)) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have hν : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      rootField' p.1.1 E γ (p.2, gridTime g k) := by
    have h := hroot.comp hφ
    exact h
  have hGm : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      stateG' p.1.1 E γ (p.2, gridTime g k) := by
    have h := hG.comp hφ
    exact h
  have hH : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      p.1.1 := measurable_subtypeVal.comp measurable_fst
  have hD : Measurable (fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (stateData' p.1.1 E γ (p.2, gridTime g k)).m) ∧
      Measurable (fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (stateData' p.1.1 E γ (p.2, gridTime g k)).β) ∧
      Measurable (fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (stateData' p.1.1 E γ (p.2, gridTime g k)).G) ∧
      Measurable (fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        (stateData' p.1.1 E γ (p.2, gridTime g k)).ν) := by
    have h3 : Measurable fun _ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        1 / γ := measurable_const
    have h4 : Measurable fun _ : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
        remVar γ (gridTime g k) := measurable_const
    exact ⟨h3, h4, hGm, hν⟩
  have hQ : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      analyticQ (stateG' p.1.1 E γ (p.2, gridTime g k)) (remVar γ (gridTime g k)) := by
    refine Measurable.of_eval_matrix _ fun x z => ?_
    simp only [analyticQ, Matrix.of_apply]
    have := hGm.eval_matrix (i := x) (j := z)
    fun_prop
  have hPc : Continuous fun w : Matrix (Site l) (Site l) ℂ × (Site l → ℝ) × (Site l → ℂ) =>
      (fieldPencil (respHam' w.1 w.2.1) E (remVar γ (gridTime g k)) w.2.2).det := by
    unfold fieldPencil respHam'
    fun_prop
  have hdet : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      (fieldPencil (respHam' p.1.1 p.2) E (remVar γ (gridTime g k))
        (rootField' p.1.1 E γ (p.2, gridTime g k))).det := by
    have h := hPc.measurable.comp (hH.prodMk (measurable_snd.prodMk hν))
    exact h
  have hdom : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      (p.2, gridTime g k) ∈ rootDomain' p.1.1 E γ := by
    simp only [stopRun_domain_iff]
    unfold IsPositiveRoot
    simp only [isUnit_iff_ne_zero]
    refine ((measurableSet_setOfPred.1 ((measurableSet_singleton 0).preimage hdet).compl).and
      ((Measurable.forall fun x => ?_).and (Measurable.forall fun x => ?_))).and
      (Measurable.exists fun r => measurable_const.and (measurable_const.and
        (stopRun_meas_opNorm hQ r)))
    · exact measurableSet_setOfPred.1 (measurableSet_eq_fun hν.eval hGm.eval_matrix)
    · have := hν.eval (a := x)
      fun_prop
  have hguardD : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => RespGuard (stateData' p.1.1 E γ (p.2, gridTime g k)) q J Ac KV KI kI := by
    unfold RespGuard
    refine (stopRun_meas_opNorm hQ q).and ((measurableSet_setOfPred.1 (measurableSet_le
      (stopRun_meas_J hD 0) measurable_const)).and ((stopRun_meas_glob (Ac ^ 2) hD
        (stopRun_meas_C hD)).and ((measurableSet_setOfPred.1 (measurableSet_le
          (stopRun_meas_I hD kI) measurable_const)).and ((stopRun_meas_massCap KV hD).and ?_))))
    obtain ⟨hm, hβ, -, -⟩ := hD
    simp only [RespData.h]
    fun_prop
  have hcap : Measurable fun p : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      FieldCap (stateData' p.1.1 E γ (p.2, gridTime g k)) V := by
    unfold FieldCap
    refine Measurable.forall fun x => ?_
    have := hD.2.2.2.eval (a := x)
    simp only [RespData.y]
    fun_prop
  exact measurableSet_setOfPred.2 (hdom.and (hguardD.and hcap))

omit [NeZero l] in
/-- The draw of step `k` is measurable for the past at node `k + 1`. -/
private theorem stopRun_drawAt {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (k : ℕ) : Measurable[gridPast (k + 1)] (fun ω : GridSpace (Site l) n Ωs => drawAt ω k) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k + 1)
  by_cases h : k < n
  · simp only [drawAt, dite_eq_left h]
    exact Measurable.of_comap_le
      (le_sup_of_le_right (le_iSup₂_of_le (⟨k, h⟩ : Fin n) (Nat.lt_succ_self k) le_rfl))
  · simp only [drawAt, dite_eq_right h]
    exact measurable_const

/-- The frozen run with the history-dependent guard is adapted: the state at relative index `m`
and its alive event are measurable at node `k₀ + m`. -/
private theorem stopRun_st {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
  classical
  induction m with
  | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
  | succ m ih =>
    have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
        gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
    have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
    have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
      stopRun_drawAt (r.k₀ + m)
    have hH : Measurable fun ω =>
        (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
      (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
    have hbox : MeasurableSet
        {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun y =>
        measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
          measurable_const
    have hgd : MeasurableSet {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
      (hH.prodMk hZ) (hguard (r.k₀ + m))
    have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
        ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
      (hle _ ih.2).inter (hgd.inter hbox)
    have hval : (fun ω => (r.st ω (m + 1)).2) = fun ω =>
        if (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
            ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x then
          (r.st ω m).2 + Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m)) • drawAt ω (r.k₀ + m)
        else (r.st ω m).2 := by
      funext ω
      exact apply_ite Prod.snd _ _ _
    have halive : {ω | (r.st ω (m + 1)).1 = true} =
        {ω | (r.st ω m).1 = true ∧ (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧
          ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Run.st, frozenSeq]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false (by simp) h
    refine ⟨?_, halive ▸ hstep⟩
    rw [hval]
    exact Measurable.ite hstep
      (hZ.add (hdraw.const_smul (Real.sqrt (r.g.stepVarN r.γ (r.k₀ + m))))) hZ

end Meas

/-- Each violation event of the common stop is measurable at its node (§9.1.3: the tests are
measurable functions of the base matrix and of the frozen states at nodes `≤ k₀ + j`). -/
theorem commonBad_measurable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (l : ℕ) [NeZero l] (r : Run l n Ωs) (sc : Schedule) (Gs : ℕ → Spatial.CellGrid l)
    (C₀ η₀ wlen : ℝ) (low : Finset ℕ) (Hc Hp : ℕ → ℝ) (env : ℝ → ℝ)
    (hroot : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => rootField' q.1.1 r.E r.γ q.2)
    (hG : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      ((Site l → ℝ) × ℝ) => stateG' q.1.1 r.E r.γ q.2)
    (hguard : ∀ k, MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) | q.2 ∈ respGuardSet' q.1.1 r.E r.γ r.gp.q r.gp.J r.gp.Ac r.gp.KV r.gp.K40
        ((l : ℝ) ^ 2) 40 r.g k})
    (hbase : r.BaseOK) (hz : Measurable[gridPast r.k₀] r.z₀) (j : ℕ) :
    MeasurableSet[gridPast (r.k₀ + j)]
      {ω | commonBad r sc Gs C₀ η₀ wlen low Hc Hp env j ω} := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + j)
  have hH : Measurable fun ω =>
      (⟨r.H0 ω, hbase.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hbase.1.mono (gridPast_mono (by omega)) le_rfl).subtype_mk
  have hZ : ∀ j' ≤ j, Measurable fun ω => (r.st ω j').2 := fun j' hj' =>
    (stopRun_st r hguard hbase hz j').1.mono (gridPast_mono (by omega)) le_rfl
  have hq : ∀ j' ≤ j, Measurable fun ω => ((⟨r.H0 ω, hbase.2 ω⟩ :
      {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ((r.st ω j').2, r.t j')) :=
    fun j' hj' => hH.prodMk ((hZ j' hj').prodMk measurable_const)
  have hD : ∀ j' ≤ j, Measurable (fun ω => (r.dat ω j').m) ∧
      Measurable (fun ω => (r.dat ω j').β) ∧ Measurable (fun ω => (r.dat ω j').G) ∧
      Measurable (fun ω => (r.dat ω j').ν) := by
    intro j' hj'
    have h1 := hG.comp (hq j' hj')
    have h2 := hroot.comp (hq j' hj')
    have h3 : Measurable fun _ : GridSpace (Site l) n Ωs => 1 / r.γ := measurable_const
    have h4 : Measurable fun _ : GridSpace (Site l) n Ωs => remVar r.γ (r.t j') :=
      measurable_const
    exact ⟨h3, h4, h1, h2⟩
  have halive : Measurable fun ω => (r.st ω j).1 = true :=
    measurableSet_setOfPred.1 (stopRun_st r hguard hbase hz j).2
  have hgd : Measurable fun ω => (r.st ω j).2 ∈ r.guard ω (r.k₀ + j) :=
    measurableSet_setOfPred.1 ((hH.prodMk (hZ j le_rfl)) (hguard (r.k₀ + j)))
  have hnode := stopRun_meas_nodeTests sc (r.t j) (r.t 0) (Gs j) C₀ low Hc Hp (env (r.t j))
    (hD j le_rfl)
  have hpair : Measurable fun ω => ∀ j' ≤ j,
      MassPair (r.dat ω j') (r.dat ω j) (r.t j') (r.t j) η₀ :=
    Measurable.forall fun j' => Measurable.forall fun hj' =>
      stopRun_meas_massPair (hD j' hj') (hD j le_rfl) _ _ η₀
  have hwin : Measurable fun ω => ∀ j' ≤ j, r.t j - r.t j' ≤ wlen →
      WindowComp sc (r.dat ω j') (r.dat ω j) (r.t j') (r.t j) :=
    Measurable.forall fun j' => Measurable.forall fun hj' => measurable_const.imp
      (stopRun_meas_windowComp sc (hD j' hj').2.2.2 (hD j le_rfl).2.2.2 _ _)
  exact measurableSet_setOfPred.2 (halive.and (hgd.and (hnode.and (hpair.and hwin)))).not

end Anderson2D.Flow
