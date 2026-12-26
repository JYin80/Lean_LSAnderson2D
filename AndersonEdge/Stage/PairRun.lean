module

public import AndersonEdge.Stage.ProcessRoot
public import AndersonEdge.Stage.StepTest
public import AndersonEdge.Stage.FixedShiftTest
public import Anderson2D.Stage.PairTestsProb
public import Anderson2D.Stage.PairTestsRun

/-!
# The stage tests of the pair functionals (§18.3 [sec:mixture])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

section

/-- The scale `K = 𝔪/Y`. -/
theorem pair_K_eq (𝔪 : ℝ) (m : ℂ) : pair_K 𝔪 m = 𝔪 / m.im := by
  rw [pair_K, one_div_mul_eq_div, one_div_div]

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
  (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
  (ω : GridSpace (Site l) n Ωs) (r : ℕ)

/-- The hypotheses on the path for a window of the stage `r` from the node `i₀` to the node `i₂`,
which may be the state before the next join: sizes at most `V`, good nodes before `i₂`, bounded
draws, small remainders `ϖ` per unit time and second-order sums at most `tolχ`. -/
structure Pair_Run (V ϖ tolχ : ℝ) (i₀ i₂ : ℕ) : Prop where
  /-- The corrections are symmetric. -/
  sym : ∀ j ω, (ℰ j ω).IsSymm
  /-- The joins increase. -/
  mono : StrictMono k
  /-- `𝔪 ≥ 1`. -/
  h𝔪 : 1 ≤ 𝔪
  /-- The variance is positive. -/
  hγ : 0 < γ
  /-- `γ ≤ 1/𝔪`. -/
  hγ𝔪 : γ * 𝔪 ≤ 1
  /-- `Y > 0`. -/
  hY : 0 < m.im
  /-- `𝔟 > 1`. -/
  h𝔟 : 1 < 𝔟
  /-- The window starts in the stage `r`. -/
  start : k r ≤ i₀
  /-- The window is not empty. -/
  lt : i₀ < i₂
  /-- The window ends at the next join at the latest. -/
  stop : i₂ ≤ k (r + 1)
  /-- The nodes are nodes of the grid. -/
  le_n : i₂ ≤ n
  /-- `Y ≥ V^{−1}`. -/
  V_Y : V⁻¹ ≤ m.im
  /-- `Y ≤ V`. -/
  Y_V : m.im ≤ V
  /-- The number of sites. -/
  l_V : (l : ℝ) ^ 2 ≤ V
  /-- The remaining variance. -/
  β_V : ∀ i < i₂, (remVar γ (gridTime g i))⁻¹ ≤ V
  /-- The free root. -/
  m_V : ‖m‖ + m.im + 2 / m.im ≤ V
  /-- The radius of the continuation. -/
  ρ_pos : 0 < ρ
  /-- The radius is small. -/
  ρ_le : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)
  /-- The root exists before `i₂`. -/
  some : ∀ i, k r ≤ i → i < i₂ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome
  /-- The nodes before `i₂` are good. -/
  good : ∀ i, k r ≤ i → i < i₂ → fixed_Good m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)
  /-- Good draws make small steps. -/
  stp : ∀ i, i₀ ≤ i → i < i₂ → fixed_Stp γ ρ V ϖ g ω i
  /-- The draws are bounded and the second-order sums of the resolvent are small. -/
  tests : StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) []
    [fixed_X 0] 1 tolχ ω r

end

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)

/-- The coefficient of the scalar test of two lists at the stage `r`, stopped with the stage:
`Z·ȳᵀR_u(∂_yG)R_ux̄` before the stop and zero after it. -/
def pair_tc {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N)) (i : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : ℂ :=
  let d₀ := stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀
  pair_val d₀.mass ((T.Z : ℂ) • (pair_R d₀ * stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k
    (fixed_OK E 𝔪 γ 𝔟 ρ m g k c) r (fixed_X 0) i y ω * pair_R d₀)) w

/-- The scalar grid martingale of a test up to the node `k₂`. -/
def pair_tm {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (k₂ : ℕ) (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N))
    (ω : GridSpace (Site l) n Ωs) : ℂ :=
  ∑ i ∈ Finset.Ico T.i₀ k₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
    ∑ y, ((drawAt ω i y : ℝ) : ℂ) * pair_tc E 𝔪 γ 𝔟 ρ m g k c r T w i y ω

/-- The bracket of the scalar grid martingale of a test up to the node `k₂`. -/
def pair_tb {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (k₂ : ℕ) (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N))
    (ω : GridSpace (Site l) n Ωs) : ℝ :=
  ∑ i ∈ Finset.Ico T.i₀ k₂, g.stepVarN γ i *
    ∑ y, ‖pair_tc E 𝔪 γ 𝔟 ρ m g k c r T w i y ω‖ ^ 2

open Classical in
/-- The prior weight of the lists of a test whose martingale is at least `v` with bracket at most
`B` at the node `k₂`. -/
def pair_tp {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (k₂ : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ :=
  ∑ w, if T.v ≤ ‖pair_tm E 𝔪 γ 𝔟 ρ m g k c r T k₂ w ω‖ ∧ pair_tb E 𝔪 γ 𝔟 ρ m g k c r T k₂ w ω ≤ T.B
    then pair_prior2 T.N T.q T.I T.J w else 0

/-- A test holds: the prior weight stays below its threshold at every node of the stage. -/
def pair_tOK {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∀ k₂, T.i₀ ≤ k₂ → k₂ ≤ k (r + 1) → pair_tp E 𝔪 γ 𝔟 ρ m g k c r T k₂ ω < T.κ

/-- The tests of §18.3 [sec:mixture] at the stage `r` for a finite family: bounded draws, small
second-order sums of the resolvent, and the scalar tests of the family. -/
def pair_T {α : Type} (Ts : ℕ → α → Pair_Test l) (tolχ : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (r : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) []
      [fixed_X 0] 1 tolχ ω r ∧ ∀ a, pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r (Ts r a) ω}

end

section

variable {l : ℕ} [NeZero l] {n : ℕ}

/-- A state with the scale and the width of the process at the time `s`; it fixes the distances. -/
def pair_ref (l : ℕ) [NeZero l] (𝔪 γ : ℝ) (m : ℂ) (s : ℝ) : RespData l :=
  ⟨pair_K 𝔪 m, m.im ^ 2 * remVar γ s, 0, 0⟩

end

section

variable {l : ℕ} [NeZero l] {n : ℕ}
variable (𝔪 γ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)

/-- The allowance `A_u = A₀(u)` at the time `u` of the stage `r`, for the first stage start `j` of
the tests. -/
def pair_Au (W : Pair_Wt) (j : ℝ) (r : ℕ) (u : ℝ) : ℝ :=
  pairCap W.B (pair_K 𝔪 m) (gridTime g (k r)) (min j (gridTime g (k r))) u

/-- The global test of the rectangles `I, J` on the windows that start at the node `i₀`: value
`A_u²/1600000`, bracket `4C_g(A_u⁸/K)·20`, threshold `e^{−13q(1 + log A_u)}`. -/
def pair_glob (W : Pair_Wt) (N : ℕ) (j : ℝ) (r i₀ : ℕ) (I J : Finset (Site l)) : Pair_Test l :=
  let A := pair_Au 𝔪 m g k W j r (gridTime g i₀)
  let q := ⌊pair_K 𝔪 m / A ^ W.μ⌋₊
  { i₀ := i₀, N := N, q := q, I := I, J := J, Z := 1
    v := A ^ 2 / 1600000
    B := 4 * (W.Cg * A ^ 8 / pair_K 𝔪 m * 20)
    κ := Real.exp (-(13 * q * (1 + Real.log A))) }

/-- The test of the pair `I, J` at the mesh point `f` on the windows that start at the node `i₀`:
factor `w₁(ρ_IJ(f))`, value `U/16` with `U = A_u^{2.2}`, bracket `4C₁(U²/q)·40/k`, threshold
`e^{−13q}`. -/
def pair_loc (W : Pair_Wt) (N : ℕ) (j : ℝ) (r i₀ : ℕ) (f : ℝ) (I J : Finset (Site l)) :
    Pair_Test l :=
  let A := pair_Au 𝔪 m g k W j r (gridTime g i₀)
  let q := ⌊pair_K 𝔪 m / A ^ W.μ⌋₊
  { i₀ := i₀, N := N, q := q, I := I, J := J
    Z := pair_test (pair_ref l 𝔪 γ m (gridTime g i₀)) W.δ W.b W.ζm (gridTime g (k r)) W.k
      (gridTime g i₀) f I J
    v := A ^ (2.2 : ℝ) / 16
    B := 4 * (W.C₁ * (A ^ (2.2 : ℝ)) ^ 2 / q * (40 / W.k))
    κ := Real.exp (-(13 * q)) }

/-- The tests of §18.3 [sec:mixture] at the stage `r`: global tests on windows that start every
`10`, pair tests on windows that start every `20/k`, with mesh points every `1/F`. -/
def pair_fam {α : Type} (W : α → Pair_Wt) (P Nf N : ℕ) (F j : ℝ) (r : ℕ) (a : Pair_Ix α P Nf l) :
    Pair_Test l :=
  match a with
  | (w, true, p, _, I, J) => pair_glob 𝔪 m g k (W w) N j r (pair_node g k r (p * 10)) I J
  | (w, false, p, e, I, J) => pair_loc 𝔪 γ m g k (W w) N j r (pair_node g k r (p * (20 / (W w).k)))
      (gridTime g (k r) + e / F) I J

end

/-! ### The grid martingale of a window -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

section

variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
  (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
  (ω : GridSpace (Site l) n Ωs) (r : ℕ)

/-- The derivative `∂_yG` of the resolvent at the node `i` of the stage `r` in the potential. -/
def pairRun_dG (i : ℕ) (y : Site l) : Matrix (Site l) (Site l) ℂ :=
  of fun a b => fderiv ℝ (fun Z => stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fixed_X 0) i Z a b)
    (gridX g γ i ω) (Pi.single y 1)

/-- §18.3 [sec:mixture]: the coefficient of the scalar test on two lists, for the window that starts
at the node `i₀`: `Z·ȳᵀR_u(∂_yG)R_ux̄` in the frozen mass `c⁰`. -/
def pairRun_coef {N q : ℕ} (i₀ : ℕ) (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) (i : ℕ) (y : Site l) : ℂ :=
  let d₀ := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀
  pair_val d₀.mass ((Z : ℂ) • (pair_R d₀ * pairRun_dG E 𝔪 γ 𝔟 ρ m g ℰ k ω r i y * pair_R d₀)) w

/-- The scalar grid martingale of two lists on the nodes `i₀ ≤ i < i₂`. -/
def pairRun_mart {N q : ℕ} (i₀ i₂ : ℕ) (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) : ℂ :=
  ∑ i ∈ Finset.Ico i₀ i₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) *
    ∑ y, ((drawAt ω i y : ℝ) : ℂ) * pairRun_coef E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ Z w i y

/-- The bracket of the scalar grid martingale of two lists on the nodes `i₀ ≤ i < i₂`. -/
def pairRun_brk {N q : ℕ} (i₀ i₂ : ℕ) (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) : ℝ :=
  ∑ i ∈ Finset.Ico i₀ i₂, g.stepVarN γ i *
    ∑ y, ‖pairRun_coef E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ Z w i y‖ ^ 2

/-- The state at the `q`-th node of a window that starts at the node `i₀`. -/
abbrev pairRun_ds (i₀ q : ℕ) : RespData l := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i₀ + q)

/-- The matrix of the window from the node `i₀` to the node `i₂`:
`D_sC_sD_s − C_u − ΣΔ_iD_iC_i𝒱_iC_iD_i`. -/
def pairRun_M (i₀ i₂ : ℕ) : Matrix (Site l) (Site l) ℂ :=
  let ds := pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀
  ratioDiag (ds 0) (ds (i₂ - i₀)) * (ds (i₂ - i₀)).C * ratioDiag (ds 0) (ds (i₂ - i₀)) -
    (ds 0).C - ∑ q ∈ Finset.range (i₂ - i₀),
      ((gridTime g (i₀ + (q + 1)) - gridTime g (i₀ + q) : ℝ) : ℂ) • pair_dr (ds 0) (ds q)

end

variable {E 𝔪 γ 𝔟 ρ V ϖ tolχ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {r i₀ i₂ : ℕ}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scale `K = 𝔪/Y` and the width `β = Y²γe^{−s}` along the run. -/
private theorem pair_ds_size (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i : ℕ) :
    (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m = 𝔪 / m.im ∧
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).β = m.im ^ 2 * remVar γ (gridTime g i) :=
  ⟨rfl, rfl⟩

/-- Roots and good states at the nodes of a stage up to `i₂` stop the run after `i₂`. -/
private theorem pair_before {E 𝔪 γ 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k)
    {r i₂ : ℕ} (h₁ : k r ≤ i₂) (h₂ : i₂ < k (r + 1))
    (hsome : ∀ i, k r ≤ i → i ≤ i₂ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome)
    (hgood : ∀ i, k r ≤ i → i ≤ i₂ → fixed_Good m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i)) :
    i₂ - k r < stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r := by
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hOK : ∀ q, q ≤ i₂ - k r → fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω (k r + q) := by
    intro q hq
    have h1 : k r ≤ k r + q := Nat.le_add_right _ _
    have h3 : k r + q ≤ i₂ := by omega
    refine ⟨?_, ?_⟩
    · rw [stageRoot_eq_E, hcE,
        ← stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r _ h1 (by omega)]
      exact hsome _ h1 h3
    · rw [stageData_eq_E, hcE, ← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r _ h1 (by omega)]
      exact hgood _ h1 h3
  exact (stepTestProb_lt_stop_iff _ k r (by omega)).2 hOK

/-- The node facts of a window: the draws, the stop after the window, and the roots up to `i₂`. -/
private theorem Pair_Run.pair_nodes (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) :
    i₂ ≤ k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r ∧
      (∀ i, i₀ ≤ i → i < i₂ → ∀ y, |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ))) ∧
      ∀ i, i₀ ≤ i → i ≤ i₂ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome ∧
        RootState (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i) := by
  have h1 := h.start
  have h2 := h.lt
  have h3 := h.stop
  have h4 := h.le_n
  have hst : i₂ ≤ k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r := by
    have := pair_before (i₂ := i₂ - 1) h.sym h.mono (by omega) (by omega)
      (fun i hi hi' => h.some i hi (by omega)) (fun i hi hi' => h.good i hi (by omega))
    omega
  have hdr : ∀ i, i₀ ≤ i → i < i₂ → ∀ y,
      |drawAt ω i y| ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)) :=
    fun i hi hi' => h.tests.1 i (by omega) (by omega) (by omega)
  have h𝔪 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hsome : ∀ i, i₀ ≤ i → i ≤ i₂ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome := by
    intro i hi hi'
    rcases hi'.lt_or_eq with hlt | heq
    · exact h.some i (by omega) hlt
    · subst heq
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h5 := fixed_runStep_at l E 𝔪 γ 𝔟 ρ V m g ℰ k ω r j h.sym h.mono h𝔪 h.hγ
        h.hY h.h𝔟 (by omega) (by omega)
        h.V_Y h.Y_V h.l_V (h.β_V j (by omega)) h.m_V h.ρ_pos h.ρ_le (h.some j (by omega) (by omega))
        (h.good j (by omega) (by omega))
      exact (h5.2.2 (by omega) (h.stp j (by omega) (by omega)
        (hdr j (by omega) (by omega))).1).1
  exact ⟨hst, hdr, fun i hi hi' => ⟨hsome i hi hi', rowNode_rootState E 𝔪 γ 𝔟 ρ m g ℰ k ω h.sym
    h.mono h.hγ h𝔪 h.hY h.h𝔟 r i (by omega) (by omega) (hsome i hi hi')⟩⟩

/-- §18.3 [sec:mixture], the increment of `D_sC_sD_s` over a window: the matrix of the window is
`R_u(Σ_i√v_iΣ_yw_{i,y}∂_yG_i + E)R_u` with the entries of `E` at most `tolχ + ϖ(s − u)`. -/
private theorem Pair_Run.pair_tele (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) :
    ∃ Er : Matrix (Site l) (Site l) ℂ,
      (∀ a b, ‖Er a b‖ ≤ tolχ + ϖ * (gridTime g i₂ - gridTime g i₀)) ∧
      pairRun_M E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂ = pair_R (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀) *
        ((∑ i ∈ Finset.Ico i₀ i₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • pairRun_dG E 𝔪 γ 𝔟 ρ m g ℰ k ω r i y) + Er) *
        pair_R (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀) := by
  obtain ⟨hst, hdr, hnd⟩ := h.pair_nodes
  have h1 := h.start
  have h2 := h.lt
  have h3 := h.stop
  have h4 := h.le_n
  have h𝔪 : 0 < 𝔪 := by linarith [h.h𝔪]
  set d : ℕ → RespData l := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r with hdd
  set F := stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (fixed_X 0) with hF
  set Δ : ℕ → ℝ := fun i => gridTime g (i + 1) - gridTime g i with hΔd
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ h.sym j ω
  have hobs : stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r = stageObsFnE E 𝔪 γ 𝔟 ρ m g ℰ k ω r := by
    rw [stageObsFn_eq_E, hcE]
  obtain ⟨-, -, hchaos⟩ := h.tests
  set w' : ℕ → Site l → ℂ := fun i y => ((drawAt ω i y : ℝ) : ℂ) with hw'
  set P : ℕ → Matrix (Site l) (Site l) ℂ := fun i => ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
    ∑ y, w' i y • pairRun_dG E 𝔪 γ 𝔟 ρ m g ℰ k ω r i y with hP
  set X : ℕ → Site l → Site l → ℂ := fun i a b => ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
    (w' i ⬝ᵥ (stageHess (F i) (gridX g γ i ω) a b *ᵥ w' i) -
      (stageHess (F i) (gridX g γ i ω) a b).trace) with hX
  have hone : ∀ i ∈ Finset.Ico i₀ i₂, ∀ a b, ‖fixed_G (d (i + 1)) 0 a b -
      fixed_G (d i) 0 a b -
      (Δ i : ℂ) * (fixed_G (d i) 0 * fixed_V (d i) 0 * fixed_G (d i) 0) a b -
      P i a b - X i a b‖ ≤ ϖ * Δ i := by
    intro i hi a b
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
    have h5 := fixed_runStep_at l E 𝔪 γ 𝔟 ρ V m g ℰ k ω r i h.sym h.mono h𝔪 h.hγ
        h.hY h.h𝔟 (by omega) (by omega)
      h.V_Y h.Y_V h.l_V (h.β_V i hi2) h.m_V h.ρ_pos h.ρ_le (h.some i (by omega) hi2)
      (h.good i (by omega) hi2)
    have h6 := h.stp i hi1 hi2 (hdr i hi1 hi2)
    exact (((h5.2.2 (by omega) h6.1).2.2 0 le_rfl a b).2).trans h6.2
  set S := ∑ i ∈ Finset.Ico i₀ i₂, (Δ i : ℂ) •
    (fixed_G (d i) 0 * fixed_V (d i) 0 * fixed_G (d i) 0) with hS
  set M := ∑ i ∈ Finset.Ico i₀ i₂, P i with hM
  refine ⟨fixed_G (d i₂) 0 - fixed_G (d i₀) 0 - S - M, fun a b => ?_, ?_⟩
  · have e1 : (fixed_G (d i₂) 0 - fixed_G (d i₀) 0 - S - M) a b =
        (∑ i ∈ Finset.Ico i₀ i₂, X i a b) +
        ∑ i ∈ Finset.Ico i₀ i₂, (fixed_G (d (i + 1)) 0 a b - fixed_G (d i) 0 a b -
          (Δ i : ℂ) * (fixed_G (d i) 0 * fixed_V (d i) 0 * fixed_G (d i) 0) a b -
          P i a b - X i a b) := by
      simp only [hM, hS, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib]
      have := Finset.sum_Ico_sub (fun i => fixed_G (d i) 0 a b) h2.le
      rw [Finset.sum_sub_distrib] at this
      linear_combination -this
    have h5 := hchaos (fixed_X 0) (List.mem_singleton.2 rfl) i₀ i₂ h1 h2.le hst a b
    rw [hobs] at h5
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add h5 ?_)
    refine (norm_sum_le_of_le _ fun i hi => hone i hi a b).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_Ico_sub _ h2.le]
  · have hR := fun i hi hi' => (hnd i hi hi').2
    have e2 : i₀ + (i₂ - i₀) = i₂ := by omega
    have e3 : ∑ q ∈ Finset.range (i₂ - i₀),
        ((gridTime g (i₀ + (q + 1)) - gridTime g (i₀ + q) : ℝ) : ℂ) • pair_dr (d i₀) (d (i₀ + q)) =
        pair_R (d i₀) * S * pair_R (d i₀) := by
      rw [hS, Finset.sum_Ico_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := Finset.mem_range.1 hq
      rw [Matrix.mul_smul, Matrix.smul_mul, pair_frozen_drift (hR (i₀ + q) (by omega) (by omega))]
      rfl
    unfold pairRun_M pairRun_ds
    simp only [e2, add_zero]
    rw [e3, pair_frozen (hR i₂ h2.le le_rfl), ← pair_frozen_start (hR i₀ le_rfl h2.le)]
    noncomm_ring

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The scalar martingale of two lists is the form of the matrix martingale on the lists. -/
private theorem pair_mart_eq {N q : ℕ} (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i₀ i₂ : ℕ) (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) :
    pairRun_mart E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w =
      pair_val (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).mass ((Z : ℂ) •
        (pair_R (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀) *
          (∑ i ∈ Finset.Ico i₀ i₂, ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω i y : ℝ) : ℂ) • pairRun_dG E 𝔪 γ 𝔟 ρ m g ℰ k ω r i y) *
          pair_R (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀))) w := by
  rw [Matrix.mul_sum, Matrix.sum_mul, pair_val_smul, pair_val_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, pair_val_smul, Matrix.mul_sum, Matrix.sum_mul,
    pair_val_sum, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, pair_val_smul, pairRun_coef]
  simp only [pair_val_smul]
  ring

/-- §18.3 [sec:mixture]: on two lists the form of `Z𝓜` and the scalar grid martingale differ by at
most `2ZV²(tolχ + ϖ(s − u))(8(1 + N)²4^N)²`. -/
private theorem Pair_Run.pair_value (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂)
    {N q : ℕ} {Z : ℝ}
    (hZ : 0 ≤ Z)
    (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).mass z)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) :
    ‖pair_val (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).mass
        ((Z : ℂ) • pairRun_M E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂) w -
      pairRun_mart E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w‖ ≤
      Z * (2 * V ^ 2 * (tolχ + ϖ * (gridTime g i₂ - gridTime g i₀)) * pair_vb N) := by
  obtain ⟨Er, hEr, hM⟩ := h.pair_tele
  set d₀ := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ with hd₀
  set ε := tolχ + ϖ * (gridTime g i₂ - gridTime g i₀) with hε
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hEr 0 0)
  have hV0 : 0 < V := h.hY.trans_le h.Y_V
  rw [pair_mart_eq, hM, Matrix.mul_add, Matrix.add_mul, smul_add, pair_val_add, add_sub_cancel_left,
    pair_val_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ]
  refine mul_le_mul_of_nonneg_left ?_ hZ
  refine pair_val_entry hN (fun a b => ?_) w
  -- `√(βy) ≤ √2 V`
  have hβ : d₀.β ≤ V ^ 2 := by
    rw [(pair_ds_size E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).2]
    have h1 : remVar γ (gridTime g i₀) ≤ 1 := by
      unfold remVar
      have h2 : γ ≤ 1 := (le_mul_of_one_le_right h.hγ.le h.h𝔪).trans h.hγ𝔪
      have h3 : Real.exp (-gridTime g i₀) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [stb_time_nonneg g i₀])
      exact (mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
    have h4 := pow_le_pow_left₀ h.hY.le h.Y_V 2
    have h5 := sq_nonneg m.im
    nlinarith
  have hy : ∀ x, d₀.y x ≤ 3 / 2 := fun x => by
    have h1 := (Complex.abs_im_le_norm _).trans ((h.good i₀ h.start h.lt).2 x)
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self h.hY.ne'] at h1
    have h2 : d₀.y x = (d₀.ν x).im := rfl
    linarith [(abs_le.1 h1).2]
  have hR := (h.pair_nodes.2.2 i₀ le_rfl h.lt.le).2
  have hr : ∀ x, 0 ≤ fixed_r d₀ x ∧ fixed_r d₀ x ^ 2 ≤ 2 * V ^ 2 := fun x => by
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have hy0 := (fixed_y_pos hR x).le
    rw [fixed_r, Real.sq_sqrt (mul_nonneg hR.1.le hy0)]
    calc _ ≤ V ^ 2 * (3 / 2) := mul_le_mul hβ (hy x) hy0 (by positivity)
      _ ≤ _ := by nlinarith [sq_nonneg V]
  have e : (pair_R d₀ * Er * pair_R d₀) a b = (fixed_r d₀ a : ℂ) * Er a b * (fixed_r d₀ b : ℂ) := by
    rw [pair_R, mul_diagonal, diagonal_mul]
  rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hr a).1,
    Real.norm_of_nonneg (hr b).1]
  have h6 : fixed_r d₀ a * fixed_r d₀ b ≤ 2 * V ^ 2 := by
    nlinarith [sq_nonneg (fixed_r d₀ a - fixed_r d₀ b), (hr a).2, (hr b).2]
  calc _ = fixed_r d₀ a * fixed_r d₀ b * ‖Er a b‖ := by ring
    _ ≤ 2 * V ^ 2 * ε := mul_le_mul h6 (hEr a b) (norm_nonneg _) (by positivity)

/-- §18.3 [sec:mixture]: the bracket of the scalar grid martingale of two lists over a window is at
most the integral of the rate `Σ_j|ȳᵀ(ZD_sN(j)D_s)x̄|²`. -/
private theorem Pair_Run.pair_bracket (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂)
    {N q : ℕ} (Z : ℝ)
    (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) :
    pairRun_brk E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w ≤ ∑ j ∈ Finset.range (i₂ - i₀),
      (gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) *
        pair_rate (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀)
          (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i₀ + j)) Z w := by
  obtain ⟨hst, hdr, hnd⟩ := h.pair_nodes
  have h1 := h.start
  have h3 := h.stop
  have h𝔪 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hγ := h.hγ
  rw [pairRun_brk, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  set i := i₀ + j with hi
  set d₀ := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ with hd₀
  set d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i with hd
  have hR : RootState d := (hnd i (by omega) (by omega)).2
  have hdet : IsUnit (1 - d.Qd).det := by
    have hh : 0 < d.h := div_pos hR.1 hR.2.1
    exact ((invBound_iff_opNormLe d (4 / 3) hh (fixed_y_pos hR)).mpr
      (stp_invCap (h.good i (by omega) (by omega)).1)).1
  set ri := remVar γ (gridTime g i) with hri
  have hri0 : 0 < ri := mul_pos hγ (Real.exp_pos _)
  have h5 := fixed_runStep_at l E 𝔪 γ 𝔟 ρ V m g ℰ k ω r i h.sym h.mono h𝔪 h.hγ
        h.hY h.h𝔟 (by omega) (by omega)
    h.V_Y h.Y_V h.l_V (h.β_V i (by omega)) h.m_V h.ρ_pos h.ρ_le (h.some i (by omega) (by omega))
    (h.good i (by omega) (by omega))
  have hsr : ((Real.sqrt ri : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hri0).ne'
  have hder : ∀ y, pairRun_dG E 𝔪 γ 𝔟 ρ m g ℰ k ω r i y = (-((Real.sqrt ri : ℝ) : ℂ)⁻¹) •
      (fixed_G d 0 * diagonal (fixed_p d y) * fixed_G d 0) := fun y => by
    ext a b
    have h6 := (h5.2.1 0 le_rfl a b).2.2 y
    rw [Matrix.smul_apply, pairRun_dG, of_apply, smul_eq_mul, neg_mul, ← mul_neg,
      eq_inv_mul_iff_mul_eq₀ hsr]
    exact h6
  have hcoef : ∀ y, ‖pairRun_coef E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ Z w i y‖ ^ 2 = ri⁻¹ *
      ‖pair_val d₀.mass ((Z : ℂ) • (ratioDiag d₀ d * d.Nxi y * ratioDiag d₀ d)) w‖ ^ 2 := by
    intro y
    have e : pairRun_coef E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ Z w i y = ((Real.sqrt ri : ℝ) : ℂ)⁻¹ *
        pair_val d₀.mass ((Z : ℂ) • (ratioDiag d₀ d * d.Nxi y * ratioDiag d₀ d)) w := by
      change pair_val d₀.mass ((Z : ℂ) •
        (pair_R d₀ * pairRun_dG E 𝔪 γ 𝔟 ρ m g ℰ k ω r i y * pair_R d₀)) w = _
      rw [hder, Matrix.mul_smul, Matrix.smul_mul, pair_frozen_noise hR hdet, smul_neg, neg_smul,
        neg_neg, pair_val_smul, pair_val_smul, pair_val_smul]
      ring
    rw [e, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt hri0.le]
  simp only [hcoef]
  rw [← Finset.mul_sum]
  have h7 := (stb_stepVar g hγ.le i).2
  have h8 := pair_rate_nonneg d₀ d Z w
  change g.stepVarN γ i * (ri⁻¹ * pair_rate d₀ d Z w) ≤ _
  calc _ ≤ ri * (gridTime g (i + 1) - gridTime g i) * (ri⁻¹ * pair_rate d₀ d Z w) := by
        gcongr
    _ = (gridTime g (i + 1) - gridTime g i) * pair_rate d₀ d Z w := by field_simp
    _ = _ := rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The times of a window along the run: the nodes from `i₀` to `i₂` before a mesh point `f`. -/
private theorem Pair_Run.pair_times (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) {f : ℝ}
    (hf : gridTime g i₂ ≤ f) : Pair_Times (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀) (i₂ - i₀)
      (fun q => gridTime g (i₀ + q)) f := by
  have h1 := h.lt
  refine ⟨fun i _ => stb_time_mono g (by omega), fun i hi =>
    (stb_time_mono g (by omega)).trans hf, fun i _ => ?_⟩
  rw [(pair_ds_size E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i₀ + i)).2,
    (pair_ds_size E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i₀ + 0)).2]
  simp only [remVar]
  rw [mul_assoc, mul_assoc, ← Real.exp_add]
  congr 3
  ring

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- A window of the run from its states: the scale `K` is constant, and the width decreases by the
factor `e^{−(s − u)} ≥ R^{−1}`. -/
private theorem Pair_Run.pair_window (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂)
    {C₀ a M δ b CM A R : ℝ} {ζ : ℕ → ℝ} {p : ℕ}
    (hP : ∀ q ≤ i₂ - i₀, Pair_Par δ (ζ q) b p)
    (hS : ∀ q ≤ i₂ - i₀, Pair_State (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ q) C₀ a M δ (ζ q) b p CM A)
    (hR : Real.exp (gridTime g i₂ - gridTime g i₀) ≤ R) :
    Pair_Window (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀) (i₂ - i₀) C₀ a M δ b ζ p CM A R := by
  have h1 := h.lt
  have T := h.pair_times le_rfl
  have hβ : 0 < (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ 0).β := (hS 0 (Nat.zero_le _)).root.1
  have hm : ∀ q, (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ 0).m =
      (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ q).m := fun q =>
    ((pair_ds_size E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i₀ + 0)).1).trans
      (pair_ds_size E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i₀ + q)).1.symm
  refine ⟨hP, hS, fun q _ => hm q, fun i hi => ?_, fun i hi => ?_⟩
  · rw [T.β i hi]
    exact mul_le_of_le_one_right hβ.le (Real.exp_le_one_iff.2 (by linarith [T.ge i hi]))
  · rw [T.β i hi]
    have h2 : gridTime g (i₀ + i) ≤ gridTime g i₂ := stb_time_mono g (by omega)
    have h3 : 1 ≤ R * Real.exp (-(gridTime g (i₀ + i) - gridTime g (i₀ + 0))) := by
      calc (1 : ℝ) = Real.exp (gridTime g (i₀ + i) - gridTime g i₀) *
            Real.exp (-(gridTime g (i₀ + i) - gridTime g (i₀ + 0))) := by
              rw [← Real.exp_add, add_zero, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 ?_).trans hR) (Real.exp_pos _).le
            linarith
    calc _ = (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ 0).β * 1 := (mul_one _).symm
      _ ≤ (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ 0).β *
          (R * Real.exp (-(gridTime g (i₀ + i) - gridTime g (i₀ + 0)))) :=
          mul_le_mul_of_nonneg_left h3 hβ.le
      _ = _ := by ring

end

/-! ### The probability of one test -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)

/-- The tests read the corrections only at the joins up to their stage. -/
private theorem pair_causal {α : Type} (hk : StrictMono k) (Ts : ℕ → α → Pair_Test l)
    (h₀ : ∀ r a, k r ≤ (Ts r a).i₀) (tolχ : ℝ) :
    TestCausalE (pair_T (l := l) (Ωs := Ωs) E 𝔪 γ 𝔟 ρ m g k Ts tolχ) := by
  intro ℰ ℰ' j ω h
  have hcell : (oneCell ℰ).cell = (oneCell ℰ').cell := by simp only [oneCell]
  have h' : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
      (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' =>
    ⟨by simp only [oneCell], by simp only [oneCell, h j' hj']⟩
  obtain ⟨-, hN⟩ := stepTestProb_node_causal E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') hcell
    k hk ω j h'
  have hF := fun i hi hi' => (stepTestProb_local_causal E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') hcell
    k hk ω j h' i hi hi').2
  have hOK : ∀ r, r < k (j + 1) - k j → (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω (k j + r) ↔
      fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') ω (k j + r)) := fun r hr => by
    obtain ⟨h1, h2⟩ := hN (k j + r) (by omega) (by omega)
    simp only [fixed_OK, h1, h2]
  have hST := stepTestProb_stageTestOK_congr E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') k hk _ _ []
    [fixed_X 0] 1 tolχ ω j hOK hF
  have hstop := stepTestProb_stop_congr k j hOK
  have hB : ∀ i y, i < k (j + 1) →
      stepTestBound_B E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) j
        (fixed_X 0) i y ω =
      stepTestBound_B E 𝔪 γ 𝔟 ρ m g (oneCell ℰ') k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ')) j
        (fixed_X 0) i y ω := by
    intro i y hi
    unfold stepTestBound_B
    rw [hstop]
    by_cases hc : k j ≤ i
    · rw [hF i hc hi]
    · simp only [hc, false_and, ↓reduceIte]
  have key : ∀ a, pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) j (Ts j a) ω ↔
      pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') j (Ts j a) ω := by
    intro a
    refine forall_congr' fun k₂ => forall_congr' fun _ => forall_congr' fun h2 => ?_
    have hc : ∀ w, ∀ i ∈ Finset.Ico (Ts j a).i₀ k₂, ∀ y,
        pair_tc E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) j (Ts j a) w i y ω =
          pair_tc E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') j (Ts j a) w i y ω := by
      intro w i hi y
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      unfold pair_tc
      rw [(hN (Ts j a).i₀ (h₀ j a) (by omega)).2, hB i y (by omega)]
    have e1 : ∀ w, pair_tm E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) j (Ts j a) k₂ w ω =
        pair_tm E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') j (Ts j a) k₂ w ω := fun w =>
      Finset.sum_congr rfl fun i hi => by simp only [hc w i hi]
    have e2 : ∀ w, pair_tb E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) j (Ts j a) k₂ w ω =
        pair_tb E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ') j (Ts j a) k₂ w ω := fun w =>
      Finset.sum_congr rfl fun i hi => by simp only [hc w i hi]
    simp only [pair_tp, e1, e2]
  simp only [pair_T, Set.mem_ofPred_eq, hST, key]


variable {E 𝔪 γ 𝔟 ρ m g k}

/-- The coefficients of a test are adapted. -/
private theorem pair_tc_meas {κ : Type} {c : StageCorr l (GridSpace (Site l) n Ωs) κ}
    (hk : Monotone k) (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) (r : ℕ)
    (T : Pair_Test l) (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N))
    (i : ℕ) (hi : T.i₀ ≤ i) (y : Site l) :
    Measurable[gridPast i] (pair_tc E 𝔪 γ 𝔟 ρ m g k c r T w i y) := by
  have hB := stb_B_meas E 𝔪 γ 𝔟 ρ m g c k (fixed_OK E 𝔪 γ 𝔟 ρ m g k c) r hk hΦ hV hY
    (fun i => fixed_OK_meas E 𝔪 γ 𝔟 ρ m g k c hk hΦ hV i) (fixed_borel 0) i y
  obtain ⟨-, -, hν⟩ := stageData_measurable E 𝔪 γ 𝔟 ρ m g c k hk hΦ hV T.i₀
  have hν' := hν.mono (gridPast_mono hi) le_rfl
  have hβ : ∀ ω, (stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀).β =
      m.im ^ 2 * remVar γ (gridTime g T.i₀) := fun ω => by
    simp only [stageData]
    split_ifs <;> simp only [clData, baseData]
  have hm : ∀ ω, (stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀).m = 𝔪 / m.im := fun ω => by
    simp only [stageData]
    split_ifs <;> simp only [clData, baseData]
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  have hy : ∀ x, Measurable fun ω => (stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν')
  have hmass : ∀ x, Measurable fun ω => (stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀).mass x := fun x => by
    simp only [RespData.mass, RespData.h, hβ, hm]
    exact measurable_const.mul ((hy x).pow_const 2)
  have hR : Measurable fun ω => pair_R (stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀) := by
    refine stp_meas_matrix.2 fun a b => ?_
    by_cases hab : a = b
    · subst hab
      simp only [pair_R, diagonal_apply_eq, fixed_r, hβ]
      exact Complex.measurable_ofReal.comp ((measurable_const.mul (hy a)).sqrt)
    · simp only [pair_R, diagonal_apply_ne _ hab]
      exact measurable_const
  have hM := stp_mmul (stp_mmul hR hB) hR
  have e : pair_tc E 𝔪 γ 𝔟 ρ m g k c r T w i y = fun ω => (T.Z : ℂ) *
      pair_val (stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀).mass
        (pair_R (stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀) * stepTestBound_B E 𝔪 γ 𝔟 ρ m g c k
          (fixed_OK E 𝔪 γ 𝔟 ρ m g k c) r (fixed_X 0) i y ω *
          pair_R (stageData E 𝔪 γ 𝔟 ρ m g c k ω T.i₀)) w := funext fun ω => by
    simp only [pair_tc, pair_val_smul]
  rw [e]
  exact (pair_val_meas hmass hM w).const_mul _

/-- The tests of the stage `r` are measurable for the past at the end of the stage. -/
private theorem pair_T_meas {α : Type} [Finite α] (hk : StrictMono k) (hY : m.im ≠ 0)
    {Ts : ℕ → α → Pair_Test l} {tolχ : ℝ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ)
    (hreg : ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i Z a b)
        (gridX g γ i ω)) :
    MeasurableSet[gridPast (k (r + 1))] (pair_T E 𝔪 γ 𝔟 ρ m g k Ts tolχ ℰ r) := by
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  have hOK := fun i => fixed_OK_meas E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) hk.monotone hΦ hV i
  have h1 := stepTestProb_stageTestOK_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV hY
    (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) [] [fixed_X 0] 1 tolχ r
    (fun i hi => gridPast_mono hi.le _ (hOK i)) (by simp)
    (fun X hX => by rw [List.mem_singleton.1 hX]; exact fixed_borel 0) (by simp)
    (fun X hX => by rw [List.mem_singleton.1 hX]; exact hreg)
  have hqm := fun T w i (hi : i < k (r + 1)) (hi' : Pair_Test.i₀ T ≤ i) y =>
    (pair_tc_meas (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟) (ρ := ρ) (g := g)
      hk.monotone hΦ hV hY r T w i hi'
      y).mono (gridPast_mono hi.le) le_rfl
  have hdm := fun i (hi : i < k (r + 1)) (y : Site l) => stp_drawAt_meas (Ωs := Ωs) hi y
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (r + 1))
  refine h1.inter (s₂ := {ω : GridSpace (Site l) n Ωs |
    ∀ a, pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r (Ts r a) ω}) ?_
  refine measurableSet_setOfPred.2 (Measurable.forall fun a => ?_)
  unfold pair_tOK
  refine Measurable.forall fun k₂ => Measurable.imp measurable_const ?_
  by_cases h2 : k₂ ≤ k (r + 1)
  swap
  · simp only [h2, false_implies]
    exact measurable_const
  refine Measurable.imp measurable_const (measurableSet_setOfPred.1
    (measurableSet_lt ?_ measurable_const))
  have e1 : ∀ i ∈ Finset.Ico (Ts r a).i₀ k₂, (Ts r a).i₀ ≤ i ∧ i < k (r + 1) := fun i hi =>
    ⟨(Finset.mem_Ico.1 hi).1, (Finset.mem_Ico.1 hi).2.trans_le h2⟩
  unfold pair_tp
  refine Finset.measurable_sum _ fun w _ => Measurable.ite (measurableSet_setOfPred.2
    ((measurableSet_setOfPred.1 (measurableSet_le measurable_const ?_)).and
      (measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const))))
    measurable_const measurable_const
  · exact (Finset.measurable_sum _ fun i hi => measurable_const.mul
      (Finset.measurable_sum _ fun y _ => (Complex.measurable_ofReal.comp
        (hdm i (e1 i hi).2 y)).mul (hqm _ w i (e1 i hi).2 (e1 i hi).1 y))).norm
  · exact Finset.measurable_sum _ fun i hi => measurable_const.mul
      (Finset.measurable_sum _ fun y _ => (hqm _ w i (e1 i hi).2 (e1 i hi).1 y).norm.pow_const 2)

/-- One test fails with conditional probability at most `4e^{−(v/2)²/(2B)}/κ`, on paths with
bounded draws up to the stop: the scalar maximal inequality for each pair of lists, integrated over
the prior. -/
private theorem pair_tOK_fail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hk : StrictMono k) (hY : m.im ≠ 0) (hγ : 0 < γ) {tolχ : ℝ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ) (T : Pair_Test l) (h1 : k r ≤ T.i₀)
    (h2 : T.i₀ ≤ k (r + 1)) (hv : 0 ≤ T.v) (hB : 0 < T.B) (hκ : 0 < T.κ) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r))
      {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) []
        [fixed_X 0] 1 tolχ ω r ∧ ¬ pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r T ω}
      (4 * Real.exp (-(T.v / 2) ^ 2 / (2 * T.B)) / T.κ) := by
  classical
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  set x := ∑ i ∈ Finset.range n, g.stepVarN γ i ^ (-(1 / 12 : ℝ)) with hx
  have hσ2 : Real.sqrt T.B ^ 2 = T.B := Real.sq_sqrt hB.le
  have hone := fun w => fixed_scalar_fail P g (γ := γ) (σ := Real.sqrt T.B) (t := T.v / 2)
    (x := x) hγ (Real.sqrt_pos.2 hB) (by positivity) h2
    (fun i y ω => pair_tc E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r T w i y ω)
    (fun i hi y => pair_tc_meas hk.monotone hΦ hV hY r T w i hi y)
  simp only [hσ2] at hone
  refine pair_jfb_past h1 (pair_jfb_prior (pair_prior2_law T.N T.q T.I T.J).1
    (pair_prior2_law T.N T.q T.I T.J).2.le hκ (by positivity) hone ?_)
  rintro ω ⟨hst, h⟩
  unfold pair_tOK at h
  push Not at h
  obtain ⟨k₂, hk1, hk2, hbig⟩ := h
  refine hbig.trans (Finset.sum_le_sum fun w _ => ?_)
  split_ifs with hw
  swap
  · exact mul_nonneg ((pair_prior2_law T.N T.q T.I T.J).1 w)
      (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  rw [Set.indicator_of_mem, Pi.one_apply, mul_one]
  refine ⟨fun i hi1 hi2 => ?_, k₂, hk1, hk2, hw.2, ?_⟩
  · by_cases his : i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r
    · right
      intro y
      have hin : ∀ i ∈ Finset.range n, 0 ≤ g.stepVarN γ i ^ (-(1 / 12 : ℝ)) :=
        fun i _ => Real.rpow_nonneg (stb_stepVar g hγ.le i).1 _
      rcases Nat.lt_or_ge i n with hn | hn
      · exact (hst.1 i (h1.trans hi1) his hn y).trans
          (Finset.single_le_sum hin (Finset.mem_range.2 hn))
      · have : drawAt ω i y = 0 := by
          unfold drawAt
          simp [Nat.not_lt.2 hn]
        rw [this, abs_zero]
        exact Finset.sum_nonneg hin
    · left
      intro y
      have : ¬ (k r ≤ i ∧ i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r) :=
        fun h => his h.2
      simp only [pair_tc, stepTestBound_B, this, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul,
        smul_zero, pair_val, zero_mulVec, dotProduct_zero]
  · refine le_trans (le_of_eq (by ring)) hw.1

/-- The failure bound of the tests of the stage `r`: draws, second-order sums, and the scalar tests
of the family. -/
private theorem pair_T_fail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {α : Type} [Fintype α] (hk : StrictMono k) (hY : m.im ≠ 0) (hγ : 0 < γ) (h𝔪 : 0 < 𝔪)
    {Ts : ℕ → α → Pair_Test l} {tolχ : ℝ} (hχ : 0 < tolχ)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ) {K M η : ℝ}
    (hM : ∀ i, g.stepVarN γ i ≤ M) (hη : 0 ≤ η)
    (hreg : ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i Z a b)
        (gridX g γ i ω))
    (hhess : ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i)
        (gridX g γ i ω) a b y y'‖ ≤ K)
    (hTs : ∀ a, k r ≤ (Ts r a).i₀ ∧ (Ts r a).i₀ ≤ k (r + 1) ∧ 0 ≤ (Ts r a).v ∧ 0 < (Ts r a).B ∧
      0 < (Ts r a).κ ∧
      4 * Real.exp (-((Ts r a).v / 2) ^ 2 / (2 * (Ts r a).B)) / (Ts r a).κ ≤ η) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r))
      (pair_T E 𝔪 γ 𝔟 ρ m g k Ts tolχ ℰ r)ᶜ
      (2 * Fintype.card (Site l) * (∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
          Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2)) +
        Fintype.card (Site l) ^ 2 *
          (8 * (M * γ * Fintype.card (Site l) ^ 2 * K ^ 2) / tolχ ^ 2) +
        Fintype.card α * η) := by
  classical
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  have hOK := fun i => fixed_OK_meas E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) hk.monotone hΦ hV i
  have h1 := stb_stageFail P E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV hY hγ h𝔪
    (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) hOK [] [fixed_X 0] (by simp)
    (fun X hX => by rw [List.mem_singleton.1 hX]; exact fixed_borel 0)
    (tol := 1) (tolχ := tolχ) (θ := 1)
    (T := |gridTime g (k (r + 1)) - gridTime g (k r)| + 1) (K := K) (M := M) r one_pos hχ one_pos
    (by positivity) (by linarith [le_abs_self (gridTime g (k (r + 1)) - gridTime g (k r))]) hM
    (by simp) (fun X hX => by rw [List.mem_singleton.1 hX]; exact hreg) (by simp)
    (fun X hX => by rw [List.mem_singleton.1 hX]; exact hhess)
  simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, List.length_singleton,
    Nat.cast_one, one_mul] at h1
  have hU := stb_jfb_iUnion (fun _ : α => hη) fun a => stb_jfb_le (hTs a).2.2.2.2.2
    (pair_tOK_fail (E := E) (𝔪 := 𝔪) (γ := γ) (𝔟 := 𝔟) (ρ := ρ) (m := m) (g := g) (tolχ := tolχ)
      P hk hY hγ hℰ r (Ts r a)
      (hTs a).1 (hTs a).2.1 (hTs a).2.2.1 (hTs a).2.2.2.1 (hTs a).2.2.2.2.1)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU
  have hK0 : 0 ≤ M := (stb_stepVar g hγ.le 0).1.trans (hM 0)
  refine stb_jfb_mono ?_ (stb_jfb_union ?_ (by positivity) h1 hU)
  · intro ω hω
    by_cases hst : StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) []
        [fixed_X 0] 1 tolχ ω r
    · right
      have h : ¬ ∀ a, pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r (Ts r a) ω := fun h => hω ⟨hst, h⟩
      push Not at h
      obtain ⟨a, ha⟩ := h
      exact Set.mem_iUnion.2 ⟨a, hst, ha⟩
    · exact Or.inl hst
  · have : 0 ≤ ∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
        Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    positivity

end

/-! ### The tests on a path of a window -/

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable {E 𝔪 γ 𝔟 ρ V ϖ tolχ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {r i₂ : ℕ} {T : Pair_Test l}

/-- Before the stop the coefficients of a test are those of the scalar grid martingale of the
window. -/
private theorem Pair_Run.pair_tc_eq (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ T.i₀ i₂)
    (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N)) {i : ℕ} (h1 : T.i₀ ≤ i)
    (h2 : i < i₂) (y : Site l) :
    pair_tc E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r T w i y ω =
      pairRun_coef E 𝔪 γ 𝔟 ρ m g ℰ k ω r T.i₀ T.Z w i y := by
  have h3 := h.start
  have h4 := h.stop
  have h𝔪 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hst := h.pair_nodes.1
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ h.sym j ω
  have hd : stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω T.i₀ =
      stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r T.i₀ := by
    rw [stageData_eq_E, hcE, stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k h.mono ω r T.i₀ h3 (by omega)]
  have h5 := fixed_runStep_at l E 𝔪 γ 𝔟 ρ V m g ℰ k ω r i h.sym h.mono h𝔪 h.hγ
        h.hY h.h𝔟 (by omega) (by omega)
    h.V_Y h.Y_V h.l_V (h.β_V i h2) h.m_V h.ρ_pos h.ρ_le (h.some i (by omega) h2)
    (h.good i (by omega) h2)
  have hB : stepTestBound_B E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) r
      (fixed_X 0) i y ω = pairRun_dG E 𝔪 γ 𝔟 ρ m g ℰ k ω r i y := by
    have hc : k r ≤ i ∧ i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r := by omega
    ext a b
    simp only [stepTestBound_B, hc, and_self, ↓reduceIte, of_apply, pairRun_dG]
    rw [stageObsFn_eq_E, hcE]
    exact stepTestProb_dq_eq ((h5.2.1 0 le_rfl a b).1.differentiableAt (by norm_num)) _
  unfold pair_tc pairRun_coef
  simp only [hd, hB]

/-- On a path of the window the martingale and the bracket of a test are `pairRun_mart` and
`pairRun_brk`. -/
private theorem Pair_Run.pair_test_eq (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ T.i₀ i₂)
    (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N)) :
    pair_tm E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r T i₂ w ω =
        pairRun_mart E 𝔪 γ 𝔟 ρ m g ℰ k ω r T.i₀ i₂ T.Z w ∧
      pair_tb E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r T i₂ w ω =
        pairRun_brk E 𝔪 γ 𝔟 ρ m g ℰ k ω r T.i₀ i₂ T.Z w := by
  constructor <;> refine Finset.sum_congr rfl fun i hi => ?_
  all_goals
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    simp only [h.pair_tc_eq w h1 h2]

open Classical in
/-- A test that holds bounds the prior weight of the lists with a large martingale and a small
bracket, for every bound of the bracket below that of the test. -/
private theorem Pair_Run.pair_test_lt (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ T.i₀ i₂)
    (hT : pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r T ω) {B : ℝ} (hB : B ≤ T.B) :
    ∑ w ∈ Finset.univ.filter (fun w =>
      T.v ≤ ‖pairRun_mart E 𝔪 γ 𝔟 ρ m g ℰ k ω r T.i₀ i₂ T.Z w‖ ∧
      pairRun_brk E 𝔪 γ 𝔟 ρ m g ℰ k ω r T.i₀ i₂ T.Z w ≤ B),
      pair_prior2 T.N T.q T.I T.J w < T.κ := by
  refine lt_of_le_of_lt ?_ (hT i₂ h.lt.le h.stop)
  rw [pair_tp, Finset.sum_filter]
  refine Finset.sum_le_sum fun w _ => ?_
  obtain ⟨e1, e2⟩ := h.pair_test_eq w
  rw [e1, e2]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.trans hB⟩ h2
  · exact pair_prior2_nonneg _ _ _ _ w
  · exact le_rfl

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The hypotheses of a window hold on every shorter window with the same end. -/
private theorem Pair_Run.pair_later {i₀ i₁ : ℕ} (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂)
    (h1 : i₀ ≤ i₁) (h2 : i₁ < i₂) : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₁ i₂ :=
  { h with
    start := h.start.trans h1
    lt := h2
    stp := fun i hi hi' => h.stp i (h1.trans hi) hi' }

end

/-! ### The family of tests -/

section

variable {l : ℕ} [NeZero l] {n : ℕ}

/-- The factor of a test depends on the state only through its scale and width. -/
private theorem pair_test_ref (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
    {Ωs : Fin (n + 1) → Type}
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i₀ : ℕ) (δ b ζm s₁ : ℝ) (p : ℕ) (u f : ℝ)
    (I J : Finset (Site l)) :
    pair_test (pair_ref l 𝔪 γ m (gridTime g i₀)) δ b ζm s₁ p u f I J =
      pair_test (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀) δ b ζm s₁ p u f I J := by
  have hds := pair_ds_size E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀
  have hm : (pair_ref l 𝔪 γ m (gridTime g i₀)).m =
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).m := by
    rw [hds.1]; exact pair_K_eq 𝔪 m
  have hβ : (pair_ref l 𝔪 γ m (gridTime g i₀)).β =
      (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).β := by
    rw [hds.2]; simp only [pair_ref]
  have hh := (state_scale_eq hm hβ).1
  have h := pair_rhoPair_scale (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀)
    (pair_ref l 𝔪 γ m (gridTime g i₀)) (q := 1) zero_le_one (by rw [one_mul, hh]) I J
  rw [pair_test, pair_test, h, one_mul]

variable {𝔪 γ : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ}

/-- The allowance on the nodes of a stage: at least the floor, and at most `16(B'₀ + 1)K^{.17}`. -/
private theorem pair_Au_mem {W : Pair_Wt} (hW : W.OK) (hK : 1 ≤ pair_K 𝔪 m) (j : ℝ) {r i : ℕ}
    (hi : k r ≤ i) : W.B ≤ pair_Au 𝔪 m g k W j r (gridTime g i) ∧
      pair_Au 𝔪 m g k W j r (gridTime g i) ≤ 16 * (W.B + 1) * pair_K 𝔪 m ^ (0.17 : ℝ) := by
  have hB : 0 ≤ W.B := by linarith [hW.B_ge]
  have h := stb_time_mono g hi
  exact ⟨pair_floor_le_cap hB (by linarith), pair_cap_le hB hK h ((min_le_right _ _).trans h)⟩

/-- The rate of one test of the family: at most `4e^{−K^{.25}}` for large `K`, after the weight. -/
private theorem pair_fam_rate {W : Pair_Wt} (hW : W.OK) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ {l : ℕ} [NeZero l] {n : ℕ} {𝔪 γ : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} (N : ℕ) (j : ℝ)
      {r i₀ : ℕ} (f : ℝ) (I J : Finset (Site l)), K₀ ≤ pair_K 𝔪 m → k r ≤ i₀ →
      ∀ T ∈ ({pair_glob 𝔪 m g k W N j r i₀ I J, pair_loc 𝔪 γ m g k W N j r i₀ f I J} :
        Set (Pair_Test l)),
      0 ≤ T.v ∧ 0 < T.B ∧ 0 < T.κ ∧ 4 * Real.exp (-(T.v / 2) ^ 2 / (2 * T.B)) / T.κ ≤
        4 * Real.exp (-(pair_K 𝔪 m ^ (0.25 : ℝ))) := by
  have hB1 := hW.B_ge
  obtain ⟨K₀, hK₀, hs⟩ := pair_sample_size (16 * (W.B + 1)) 1 (by linarith) one_pos
  refine ⟨K₀, hK₀, ?_⟩
  intro l _ n 𝔪 γ m g k N j r i₀ f I J hK hi T hT
  have hK1 : 1 ≤ pair_K 𝔪 m := hK₀.trans hK
  have hK0 : 0 < pair_K 𝔪 m := by linarith
  obtain ⟨hA, hA'⟩ := pair_Au_mem (g := g) (k := k) hW hK1 j hi
  set A := pair_Au 𝔪 m g k W j r (gridTime g i₀) with hAd
  have hA1 : 1 ≤ A := hB1.trans hA
  have hA0 : 0 < A := by linarith
  obtain ⟨hq0, hq, -, hq', -, -, -⟩ := hs (pair_K 𝔪 m) A W.μ 0 hK hA1 hA' hW.μ_ge hW.μ_le (by
    have := Real.log_nonneg hK1
    push_cast; nlinarith)
  set q := ⌊pair_K 𝔪 m / A ^ W.μ⌋₊ with hqd
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hlog := Real.log_nonneg hA1
  have hC₁ := hW.C₁_pos
  have hCg := hW.Cg_pos
  have hk0 : (0 : ℝ) < W.k := by exact_mod_cast hW.k_pos
  have key : ∀ x y : ℝ, 14 * q * x ≤ y → 1 ≤ x →
      4 * Real.exp (-y) / Real.exp (-(13 * q * x)) ≤
        4 * Real.exp (-(pair_K 𝔪 m ^ (0.25 : ℝ))) := by
    intro x y hxy hx
    rw [mul_div_assoc, ← Real.exp_sub]
    gcongr
    nlinarith
  rcases hT with rfl | rfl
  · refine ⟨by simp only [pair_glob]; positivity, by simp only [pair_glob, ← hAd]; positivity,
      Real.exp_pos _, ?_⟩
    have h1 := hW.exp A (pair_K 𝔪 m) 20 q hA hK0 (by norm_num) le_rfl hq'
    have h2 := key _ _ h1 (by linarith)
    simp only [pair_glob, ← hAd, ← hqd]
    refine le_trans (le_of_eq ?_) h2
    congr 3
    rw [neg_div]
    congr 2
    ring
  · refine ⟨by simp only [pair_loc, ← hAd]; positivity, by simp only [pair_loc, ← hAd]; positivity,
      Real.exp_pos _, ?_⟩
    have hU : 0 < A ^ (2.2 : ℝ) := Real.rpow_pos_of_pos hA0 _
    have h1 := pair_run_exponent_pair (C₁ := W.C₁) (U := A ^ (2.2 : ℝ)) (T := 40 / W.k) (q := 14)
      (k := W.k) (m := q) hC₁ hU hq0 (by positivity)
      (by rw [mul_div_cancel₀ _ hk0.ne']; norm_num) hW.k_ge
    have h2 := key 1 _ ((mul_one _).trans_le h1) le_rfl
    simp only [pair_loc, ← hAd, ← hqd]
    rw [mul_one] at h2
    refine le_trans (le_of_eq ?_) h2
    congr 3
    rw [neg_div]
    congr 2
    ring

/-- Every test of the family has positive thresholds, starts in its stage, and fails with rate at
most `4e^{−K^{.25}}`. -/
private theorem pair_fam_ok {α : Type} [Finite α] {W : α → Pair_Wt} (hW : ∀ a, (W a).OK) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ {l : ℕ} [NeZero l] {n : ℕ} {𝔪 γ : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ}
      (P Nf N : ℕ) (F j : ℝ) (r : ℕ) (a : Pair_Ix α P Nf l), StrictMono k → K₀ ≤ pair_K 𝔪 m →
      let T := pair_fam 𝔪 γ m g k W P Nf N F j r a
      k r ≤ T.i₀ ∧ T.i₀ ≤ k (r + 1) ∧ 0 ≤ T.v ∧ 0 < T.B ∧ 0 < T.κ ∧
        4 * Real.exp (-(T.v / 2) ^ 2 / (2 * T.B)) / T.κ ≤
          4 * Real.exp (-(pair_K 𝔪 m ^ (0.25 : ℝ))) := by
  choose K hK h using fun a => pair_fam_rate (hW a)
  obtain ⟨K₀, hK₀⟩ := Finite.bddAbove_range K
  refine ⟨max 1 K₀, le_max_left _ _, ?_⟩
  intro l _ n 𝔪 γ m g k P Nf N F j r a hk hKm
  have hKa : ∀ w, K w ≤ pair_K 𝔪 m := fun w =>
    (hK₀ (Set.mem_range_self w)).trans ((le_max_right _ _).trans hKm)
  obtain ⟨w, gl, p, e, I, J⟩ := a
  cases gl
  · have h1 := pair_node_mem (g := g) (r := r) hk (p * (20 / (W w).k))
    exact ⟨h1.1, h1.2, h w (γ := γ) N j (gridTime g (k r) + e / F) I.val J.val (hKa w) h1.1 _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  · have h1 := pair_node_mem (g := g) (r := r) hk (p * 10)
    exact ⟨h1.1, h1.2, h w (γ := γ) N j 0 I.val J.val (hKa w) h1.1 _ (Set.mem_insert _ _)⟩

end

/-! ### First contact on a path -/

section

/-- §18.3 [sec:mixture]: lists with a value of `Z𝓜` at least `v` have a scalar grid martingale at
least `v/2`, when the grid error is at most `v/2`; their bracket is at most the integrated rate. -/
private theorem Pair_Run.pair_lists {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}
    [∀ k, MeasurableSpace (Ωs k)] {E 𝔪 γ 𝔟 ρ V ϖ tolχ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {r i₀ i₂ : ℕ}
    (h : Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂) {N q : ℕ} {Z v B : ℝ} (hZ : 0 ≤ Z)
    (hN : ∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).mass z)
    (hv : Z * (2 * V ^ 2 * (tolχ + ϖ * (gridTime g i₂ - gridTime g i₀)) * pair_vb N) ≤ v / 2)
    {w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)}
    (h1 : v ≤ ‖pair_val (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).mass
      ((Z : ℂ) • pairRun_M E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂) w‖)
    (h2 : ∑ j ∈ Finset.range (i₂ - i₀), (gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) *
      pair_rate (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀)
        (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i₀ + j)) Z w ≤ B) :
    v / 2 ≤ ‖pairRun_mart E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w‖ ∧
      pairRun_brk E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w ≤ B := by
  refine ⟨?_, (h.pair_bracket Z w).trans h2⟩
  have h3 := h.pair_value hZ hN w
  have h4 := norm_sub_norm_le (pair_val (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀).mass
    ((Z : ℂ) • pairRun_M E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂) w)
    (pairRun_mart E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀ i₂ Z w)
  linarith

open Classical in
/-- §18.3 [sec:mixture], **a first contact on a pair of rectangles**. On a path that satisfies
`Pair_Run` over a window from `u = t(i₀)` to `s = t(i₂)`, let the pair line (18.3) [eq:W12] hold at
`u` with the ratio `r`, and let it fail at `s` for the pair `I, J` with the allowance `A_s`. Let `f
≥ s` be a mesh point with `k(f − u) ≤ 100`, and let `Z = w₁(ρ_IJ(f))`. Then the lists of `m =
⌊K/A_u^μ⌋` draws on which the scalar grid martingale is at least `U/16`, `U = A_u^{2.2}`, with
bracket at most `4C₁(U²/m)(s − u)` have prior weight at least `e^{−13m}`, and `m ≥ K^{.25}`. The
constant `C₁` depends on the gap constant, the low moment `C_L`, `R` and `κ`; the floor `B₀` is
chosen after `δ₁` and `C_M`; and `K` is large after `C`. -/
private theorem pair_run_pair (C₀ CL R κ : ℝ) (hC₀ : 1 ≤ C₀) (hR : 1 ≤ R) (hκ : 1 ≤ κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (a δ CM b θ μ : ℝ), 0 < a → 0 < δ → 0 ≤ CM →
    Pair_Exp (pair_sig b) θ μ → ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 γ 𝔟 ρ V ϖ tolχ : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (kj : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (st i₀ i₂ : ℕ)
      (M ζm s₁ A Au As r f : ℝ) (k N : ℕ) (I J : Finset (Site l)) (Km : ℝ),
      let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ kj ω st
      let ζ := fun q => zetaRamp ζm s₁ (gridTime g (i₀ + q))
      let T := gridTime g i₂ - gridTime g i₀
      let Z := pair_test (d i₀) δ b ζm s₁ k (gridTime g i₀) f I J
      let q := ⌊Km / Au ^ μ⌋₊
      (d i₀).m = Km →
      Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ kj ω st V ϖ tolχ i₀ i₂ →
      Pair_Window (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) C₀ a M δ b ζ k CM A R →
      (∀ j < i₂ - i₀, Pair_Low (d (i₀ + j)) δ (ζ j) b CL) →
      gridTime g i₂ ≤ f → T ≤ R → 0 ≤ ζm → 200 ≤ k → k * (f - gridTime g i₀) ≤ 100 →
      (f - gridTime g i₂) / 2 * (k + pair_far M a CM) ≤ 1 / 101 →
      B₀ ≤ Au → 1 ≤ As → A ≤ κ * Au → Au ≤ Real.exp (0.0095 * T) * As →
      0 ≤ r → (r ≤ 1 / 128 ∨ r ≤ 1 ∧ 10 ≤ k * (f - gridTime g i₀)) →
      K₀ ≤ Km → Au ≤ C * Km ^ (0.17 : ℝ) →
      1 + Real.log M ≤ C * (1 + Real.log Km) →
      (1 + N : ℝ) ≤ C * (1 + Real.log Km) → Km ≤ 2 ^ N →
      (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (d i₀).mass z) →
      pair_far M a CM * (2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N) ≤ 1 / 16 →
      (∀ I' J', Pair_Rect (d i₀) 1 I' → Pair_Rect (d i₀) 1 J' → MixLe (d i₀).mass
        (((pair_W δ (zetaRamp ζm s₁ (gridTime g i₀)) b k (rhoPair (d i₀) I' J') : ℝ) : ℂ) •
          (restr J' * (d i₀).C * restr I')) (r * Au ^ (2.2 : ℝ))) →
      Pair_Rect (d i₂) 1 I → Pair_Rect (d i₂) 1 J →
      ¬ MixLe (d i₂).mass
        (((pair_W δ (zetaRamp ζm s₁ (gridTime g i₂)) b k (rhoPair (d i₂) I J) : ℝ) : ℂ) •
          (restr J * (d i₂).C * restr I)) (As ^ (2.2 : ℝ)) →
      Km ^ (0.25 : ℝ) ≤ q ∧ Real.exp (-(13 * q : ℝ)) ≤
        ∑ w ∈ Finset.univ.filter (fun w =>
            Au ^ (2.2 : ℝ) / 16 ≤ ‖pairRun_mart E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀ i₂ Z w‖ ∧
            pairRun_brk E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀ i₂ Z w ≤
              4 * (C₁ * (Au ^ (2.2 : ℝ)) ^ 2 / q * T)),
          pair_prior2 N q I J w := by
  obtain ⟨C₁, hC₁, hW⟩ := pair_weight_pair C₀ CL R κ hR hκ
  refine ⟨C₁, hC₁, ?_⟩
  intro a δ CM b θ μ ha hδ hCM hE
  obtain ⟨θ₀, hθ₀, hdet⟩ := pair_detect_pair C₀ a δ CM R κ hC₀ ha hR hκ
  obtain ⟨Cb, hCb, hbd⟩ := pair_window_bounds C₀ a δ CM R hC₀ ha hR hCM
  set κ' := κ ^ (2.2 : ℝ) with hκ'
  have hκ1 : 1 ≤ κ' := Real.one_le_rpow hκ (by norm_num)
  set Cs := max 1 (Cb * κ' * (1 + κ' * θ₀)) with hCs
  obtain ⟨g₀, hg₀, hg₁, hW⟩ := hW Cs (le_max_left _ _)
  obtain ⟨B₀, hB₀, hW⟩ := hW b θ μ δ CM hE hδ
  refine ⟨B₀, hB₀, fun C hC => ?_⟩
  obtain ⟨K₁, hK₁, hW⟩ := hW C hC
  obtain ⟨K₂, hK₂, hsm⟩ := pair_drift_small C θ₀ hC hθ₀
  refine ⟨max (max K₁ K₂) (1 / g₀), hK₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ V ϖ tolχ m g ℰ kj ω st i₀ i₂ M ζm s₁ A Au As r f k N I J Km d ζ T Z q
    hKm h W hL hf hTR hζ hk hkf hmesh hAu hAs hAκ hcap hr hrr hK hAuK hlM hNK hKN hN htol hinit hI
    hJ hcon
  subst hKm
  have h02 := h.lt
  have e2 : i₀ + (i₂ - i₀) = i₂ := by omega
  have hAu1 : 1 ≤ Au := hB₀.trans hAu
  have hAu0 : 0 < Au := by linarith
  have hU1 : 1 ≤ Au ^ (2.2 : ℝ) := Real.one_le_rpow hAu1 (by norm_num)
  have S0 := W.state 0 (Nat.zero_le _)
  have hc0 := (pair_ward _ S0.root).2.1
  have hh0 : 0 < (d i₀).h := div_pos S0.root.1 S0.root.2.1
  have P2 := W.par (i₂ - i₀) le_rfl
  have S2 := W.state (i₂ - i₀) le_rfl
  have hA0 : 0 ≤ A := by linarith [S0.A_ge]
  have hK1 : K₁ ≤ (d i₀).m := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2 : K₂ ≤ (d i₀).m := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK3 : 1 / g₀ ≤ (d i₀).m := (le_max_right _ _).trans hK
  obtain ⟨hΔ, hΔs⟩ := pair_sum_steps g h02.le
  have T' := h.pair_times hf
  have hϑ := hsm (d i₀).m Au M hK2 hAu1 hAuK S0.M_gt hlM
  -- the pair in contact is not distant
  have hHfar : pair_H δ (ζ (i₂ - i₀)) b k (rhoPair (d i₂) I J) ≤ pair_far M a CM := by
    by_contra hcon'
    have h1 := S2.pair_heavy P2 (I := I) (J := J)
      (by change _ ≤ pair_H _ _ _ _ (rhoPair (d (i₀ + (i₂ - i₀))) I J)
          rw [e2]; exact (not_le.1 hcon').le)
    simp only [ζ, pairRun_ds, e2] at h1
    exact hcon (pair_mix_le (pair_ward _ (h.pair_nodes.2.2 i₂ h02.le le_rfl).2).2.1 h1
      (Real.one_le_rpow hAs (by norm_num)))
  have hρ0 := pair_rhoPair_nonneg (d i₂) I J
  -- the weight of the test
  have hZ0 : 0 ≤ Z :=
    pair_W_nonneg hδ.le (mul_nonneg (Real.exp_pos _).le (pair_rhoPair_nonneg _ _ _))
  have hZfar : Z ≤ pair_far M a CM := by
    have h1 := T'.pair_test_node (b := b) (i := i₂ - i₀) s₁ k hδ.le hζ P2.b_pos.le le_rfl
      (W.m_eq _ le_rfl) I J
    simp only [pairRun_ds, e2, add_zero] at h1
    refine (h1.trans (mul_le_of_le_one_left (pair_W_nonneg hδ.le hρ0)
      (Real.exp_le_one_iff.2 ?_))).trans (pair_W_le_H.trans ?_)
    · have : 0 ≤ (k : ℝ) * (f - gridTime g i₂) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
      linarith
    · simpa only [ζ, e2] using hHfar
  have hmesh' : (f - gridTime g i₂) / 2 * (k + (δ * rhoPair (d i₂) I J) ^ b) ≤ 1 / 101 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith)) hmesh
    refine le_trans ?_ hHfar
    have hx : 0 ≤ δ * rhoPair (d i₂) I J := mul_nonneg hδ.le hρ0
    have h1 : (δ * rhoPair (d i₂) I J) ^ b ≤ 1 + (δ * rhoPair (d i₂) I J) ^ k := by
      rcases le_total (δ * rhoPair (d i₂) I J) 1 with h2 | h2
      · exact (Real.rpow_le_one hx h2 P2.b_pos.le).trans (by linarith [pow_nonneg hx k])
      · have h3 := Real.rpow_le_rpow_of_exponent_le h2
          (show b ≤ (k : ℝ) by
            have : (200 : ℝ) ≤ k := by exact_mod_cast hk
            linarith [P2.b_lt])
        rw [Real.rpow_natCast] at h3
        linarith
    refine h1.trans ?_
    unfold pair_H pair_W
    refine add_le_add le_rfl (le_mul_of_one_le_right (pow_nonneg hx k) (Real.one_le_exp ?_))
    exact Real.rpow_nonneg (mul_nonneg (mul_nonneg hδ.le P2.ζ_nonneg) hρ0) _
  -- the detection
  have hwit := hdet l (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) M b ζm s₁ k A
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) (fun j => gridTime g (i₀ + j)) f Au
    As r W T' hΔ (hΔs.trans_le hTR) hζ hk hkf hAu1 (by linarith) hAκ
    (by simp only [e2, add_zero]; exact hcap) hr hrr hϑ hinit I J
    (by simp only [pairRun_ds, e2]; exact hI) (by simp only [pairRun_ds, e2]; exact hJ)
    (by simp only [pairRun_ds, e2]; exact hmesh') (by simp only [pairRun_ds, e2]; exact hcon)
  -- the two bounds of the window
  have hadm : pair_adm (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) δ b ζ k I J Z := by
    refine T'.pair_adm_test s₁ hδ.le hζ P2.b_pos.le hk hkf W.m_eq hh0 ?_ ?_
    · exact T'.pair_eligible (i := i₂ - i₀) le_rfl (W.m_eq _ le_rfl) hh0
        (by simp only [pairRun_ds, e2]; exact hI)
    · exact T'.pair_eligible (i := i₂ - i₀) le_rfl (W.m_eq _ le_rfl) hh0
        (by simp only [pairRun_ds, e2]; exact hJ)
  obtain ⟨hmix, hcol⟩ := (hbd l (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) M b ζ k A
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) W hΔ
    (hΔs.trans_le hTR)).pair_scaled hc0 hZ0 hadm
  have hA2 : A ^ (2.2 : ℝ) ≤ κ' * Au ^ (2.2 : ℝ) := by
    rw [hκ', ← Real.mul_rpow (by linarith) hAu0.le]
    exact Real.rpow_le_rpow hA0 hAκ (by norm_num)
  have hlog := Real.log_pos S0.M_gt
  set ϑ := (1 + Real.log M) / Real.sqrt (d i₀).m with hϑd
  have hϑ0 : 0 ≤ ϑ := by positivity
  have hAϑ : A ^ (2.2 : ℝ) * ϑ ≤ κ' * θ₀ := by
    calc _ ≤ κ' * Au ^ (2.2 : ℝ) * ϑ := by gcongr
      _ = κ' * (Au ^ (2.2 : ℝ) * ϑ) := by ring
      _ ≤ _ := by gcongr
  have hκθ : 0 ≤ κ' * θ₀ := by positivity
  have hf1 : Cb * A ^ (2.2 : ℝ) * (1 + A ^ (2.2 : ℝ) * ϑ) ≤ Cs * Au ^ (2.2 : ℝ) := by
    calc _ ≤ Cb * (κ' * Au ^ (2.2 : ℝ)) * (1 + κ' * θ₀) := by gcongr
      _ = Cb * κ' * (1 + κ' * θ₀) * Au ^ (2.2 : ℝ) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hf2 : Cb * (1 + A ^ (2.2 : ℝ) * ϑ) ≤ Cs := by
    calc _ ≤ Cb * κ' * (1 + κ' * θ₀) := by
          refine mul_le_mul (le_mul_of_one_le_right hCb.le hκ1) (by linarith) ?_ (by positivity)
          have := Real.rpow_nonneg hA0 (2.2 : ℝ)
          positivity
      _ ≤ _ := le_max_right _ _
  have hNg : (2 : ℝ) ^ (-(N : ℝ)) ≤ g₀ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    exact inv_le_of_inv_le₀ hg₀ (by rw [← one_div]; exact hK3.trans hKN)
  obtain ⟨hm, hfin⟩ := hW l (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) a M ζ k A Au Z
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) I J
    ((Z : ℂ) • pairRun_M E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀ i₂) N W hL hk hΔ hadm hAu hAκ hK1 hAuK hNK
    hNg hN
    (pair_mix_le hc0 hmix hf1) (fun z hz => (hcol z hz).trans
      (mul_le_mul_of_nonneg_right hf2 (Real.sqrt_nonneg _))) hwit
  refine ⟨hm, hfin.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
    fun w _ _ => pair_prior2_nonneg _ _ _ _ w)⟩
  obtain ⟨-, w1, w2⟩ := Finset.mem_filter.1 hw
  simp only [hΔs] at w2
  have hT0 : 0 ≤ 2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N := by
    have h1 := h.pair_value (N := N) (q := q) (Z := 1) zero_le_one hN w
    rw [one_mul] at h1
    exact (norm_nonneg _).trans h1
  have hv : Z * (2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N) ≤ Au ^ (2.2 : ℝ) / 8 / 2 := by
    refine (mul_le_mul_of_nonneg_right hZfar hT0).trans (htol.trans ?_)
    linarith
  obtain ⟨g1, g2⟩ := h.pair_lists hZ0 hN hv w1 w2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith, g2⟩

open Classical in
/-- §18.3 [sec:mixture], **a first contact with the global bound**. On a path that satisfies
`Pair_Run` over a window from `u = t(i₀)` to `s = t(i₂)`, let `‖C‖_mix ≤ rA_u²` at `u` and let
`‖C‖_mix ≤ A_s²` fail at `s`. Then two rectangles `B, B'` of the list have the following property:
the lists of `m = ⌊K/A_u^μ⌋` draws, `4 ≤ μ ≤ 4.4`, on which the scalar grid martingale is at least
`A_u²/1600000` with bracket at most `4C₁(A_u⁸/K)(s − u)` have prior weight at least `e^{−13m(1 + log
A_u)}`, and `m ≥ K^{.25}`. -/
private theorem pair_run_global (C₀ a δ CM R κ : ℝ) (k : ℕ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) (hR : 1 ≤ R)
    (hκ : 1 ≤ κ) (hδ : 0 < δ) (hCM : 0 ≤ CM) (hk : 5 ≤ k) :
    ∃ C₁ B₀ : ℝ, 0 < C₁ ∧ 1 ≤ B₀ ∧ ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 γ 𝔟 ρ V ϖ tolχ : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (kj : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (st i₀ i₂ : ℕ)
      (M b CL μ : ℝ) (ζ : ℕ → ℝ) (A Au As r : ℝ) (N : ℕ) (Km : ℝ),
      let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ kj ω st
      let T := gridTime g i₂ - gridTime g i₀
      let q := ⌊Km / Au ^ μ⌋₊
      (d i₀).m = Km →
      Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ kj ω st V ϖ tolχ i₀ i₂ →
      Pair_Window (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) C₀ a M δ b ζ k CM A R →
      (∀ j < i₂ - i₀, Pair_Low (d (i₀ + j)) δ (ζ j) b CL) → T ≤ R → 4 ≤ μ → μ ≤ 4.4 →
      B₀ ≤ Au → 0 ≤ As → A ≤ κ * Au → Au ≤ Real.exp (0.0095 * T) * As →
      (r ≤ 1 / 2 ∨ r ≤ 1 ∧ 2 ≤ T) →
      K₀ ≤ Km → Au ≤ C * Km ^ (0.17 : ℝ) →
      1 + Real.log M ≤ C * (1 + Real.log Km) →
      (1 + N : ℝ) ≤ C * (1 + Real.log Km) →
      (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (d i₀).mass z) →
      2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N ≤ 1 / 1600000 →
      MixLe (d i₀).mass (d i₀).C (r * Au ^ 2) → ¬ MixLe (d i₂).mass (d i₂).C (As ^ 2) →
      Km ^ (0.25 : ℝ) ≤ q ∧ ∃ B ∈ pair_list l, ∃ B' ∈ pair_list l,
        Real.exp (-(13 * q * (1 + Real.log Au) : ℝ)) ≤
        ∑ w ∈ Finset.univ.filter (fun w =>
            Au ^ 2 / 1600000 ≤ ‖pairRun_mart E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀ i₂ 1 w‖ ∧
            pairRun_brk E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀ i₂ 1 w ≤ 4 * (C₁ * Au ^ 8 / Km * T)),
          pair_prior2 N q B B' w := by
  obtain ⟨ε₀, B₁, θ₀, hε₀, hB₁, hθ₀, hdet⟩ := pair_detect_global C₀ a δ CM R κ k hC₀ ha hR hκ hδ hk
  obtain ⟨Cb, hCb, hbd⟩ := pair_window_bounds C₀ a δ CM R hC₀ ha hR hCM
  set Cs := max 1 (Cb * κ ^ 2 * (1 + κ * θ₀)) with hCs
  obtain ⟨C₁, hC₁, hW⟩ := pair_weight_global C₀ CM R κ Cs ε₀ hR hκ (le_max_left _ _) hε₀
  refine ⟨C₁, max B₁ (1 / ε₀), hC₁, hB₁.trans (le_max_left _ _), fun C hC => ?_⟩
  obtain ⟨K₁, hK₁, hW⟩ := hW C hC
  obtain ⟨K₂, hK₂, hsm⟩ := pair_drift_small C θ₀ hC hθ₀
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ V ϖ tolχ m g ℰ kj ω st i₀ i₂ M b CL μ ζ A Au As r N Km d T q hKm h W hL
    hTR hμ hμ' hAu hAs hAκ hcap hrr hK hAuK hlM hNK hN htol hinit hcon
  subst hKm
  have h02 := h.lt
  have e2 : i₀ + (i₂ - i₀) = i₂ := by omega
  have hAuB : B₁ ≤ Au := (le_max_left _ _).trans hAu
  have hAu1 : 1 ≤ Au := hB₁.trans hAuB
  have hAu0 : 0 < Au := by linarith
  have S0 := W.state 0 (Nat.zero_le _)
  have hc0 := (pair_ward _ S0.root).2.1
  have hA0 : 0 ≤ A := by linarith [S0.A_ge]
  have hK1 : K₁ ≤ (d i₀).m := (le_max_left _ _).trans hK
  have hK2 : K₂ ≤ (d i₀).m := (le_max_right _ _).trans hK
  obtain ⟨hΔ, hΔs⟩ := pair_sum_steps g h02.le
  have T' := h.pair_times le_rfl
  have hϑ := hsm (d i₀).m Au M hK2 hAu1 hAuK S0.M_gt hlM
  have hlog := Real.log_pos S0.M_gt
  set ϑ := (1 + Real.log M) / Real.sqrt (d i₀).m with hϑd
  have hϑ0 : 0 ≤ ϑ := by positivity
  have hAuϑ : Au * ϑ ≤ θ₀ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hϑ0) hϑ
    calc Au = Au ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hAu1 (by norm_num)
  have hϑ1 : ϑ ≤ θ₀ := (le_mul_of_one_le_left hϑ0 hAu1).trans hAuϑ
  obtain ⟨B, B', hB, hB', -, -, hmB, hmB', hwit⟩ := hdet l (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀)
    (i₂ - i₀) M b ζ A (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j))
    (fun j => gridTime g (i₀ + j)) (gridTime g i₂) Au As r W T' hΔ (hΔs.trans_le hTR) hAuB hAs hAκ
    (by simp only [e2, add_zero]; exact hcap) (by simp only [e2, add_zero]; exact hrr) hϑ1 hinit
    (by simp only [pairRun_ds, e2]; exact hcon)
  obtain ⟨hmix, hcol, -⟩ := hbd l (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) M b ζ k A
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) W hΔ (hΔs.trans_le hTR)
  have hκθ : 0 ≤ κ * θ₀ := by positivity
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have hf1 : Cb * A ^ 2 * (1 + ϑ) ≤ Cs * Au ^ 2 := by
    have h1 : ϑ ≤ κ * θ₀ := hϑ1.trans (le_mul_of_one_le_left hθ₀.le hκ)
    calc _ ≤ Cb * (κ * Au) ^ 2 * (1 + κ * θ₀) := by gcongr
      _ = Cb * κ ^ 2 * (1 + κ * θ₀) * Au ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have hf2 : Cb * (1 + A * ϑ) ≤ Cs := by
    have h1 : A * ϑ ≤ κ * θ₀ := by
      calc _ ≤ κ * Au * ϑ := by gcongr
        _ = κ * (Au * ϑ) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ Cb * κ ^ 2 * (1 + κ * θ₀) :=
          mul_le_mul (le_mul_of_one_le_right hCb.le hκ2) (by linarith) (by positivity)
            (by positivity)
      _ ≤ _ := le_max_right _ _
  have hεA : 1 ≤ ε₀ * Au ^ 3 := by
    have h1 : 1 ≤ ε₀ * Au := by
      have := (le_max_right _ _).trans hAu
      rwa [div_le_iff₀' hε₀] at this
    have h2 : Au ≤ Au ^ 3 := le_self_pow₀ hAu1 (by norm_num)
    exact h1.trans (by gcongr)
  obtain ⟨hm, hfin⟩ := hW l (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀) (i₂ - i₀) a M δ b CL μ ζ k A Au
    (fun j => gridTime g (i₀ + (j + 1)) - gridTime g (i₀ + j)) B B'
    (pairRun_M E 𝔪 γ 𝔟 ρ m g ℰ kj ω st i₀ i₂) N W hL hΔ hμ hμ' hAu1 hεA hAκ hK1 hAuK hNK hN hmB hmB'
    (pair_mix_le hc0 hmix hf1) (fun z => (hcol z).trans
      (mul_le_mul_of_nonneg_right hf2 (Real.sqrt_nonneg _))) hwit
  refine ⟨hm, B, hB, B', hB', hfin.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_)
    fun w _ _ => pair_prior2_nonneg _ _ _ _ w)⟩
  obtain ⟨-, w1, w2⟩ := Finset.mem_filter.1 hw
  simp only [hΔs] at w2
  have hv : 1 * (2 * V ^ 2 * (tolχ + ϖ * T) * pair_vb N) ≤ Au ^ 2 / 800000 / 2 := by
    rw [one_mul]
    refine htol.trans ?_
    linarith [one_le_pow₀ (n := 2) hAu1]
  obtain ⟨g1, g2⟩ := h.pair_lists zero_le_one hN hv
    (by rw [Complex.ofReal_one, one_smul]; exact w1) w2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith, g2⟩

end

section

/-- §18.3 [sec:mixture], **no first contact inside a stage**. Let the tests of the stage `r` hold
for a family that contains the weight `W`, and let the run be good before the node `i₂` of the
stage. If the pair line (18.3) [eq:W12] for the weight `(δ₁r)^k e^{(δ₁ζr)^b}` with the allowance
`A₀` holds at the nodes of the stage before `i₂`, with ratios `1/128` at the start of the stage,
then it holds at `i₂`. The states up to `i₂` are only assumed with the allowance `κA₀`. The
constant `C₁` depends on the gap constant, the low moment `C_L` and `κ`; the power `k` is chosen
after it, then `δ₁` and `C_M`, then the floor. -/
theorem pair_stage_line (C₀ CL κ : ℝ) (hC₀ : 1 ≤ C₀) (hκ : 1 ≤ κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p : ℕ) (a δ CM b : ℝ), 200 ≤ p → 819200 * C₁ * 14 ≤ p → 0 < a →
    Pair_Par δ 1 b p → 0 ≤ CM → ∃ Cg Bf : ℝ, 1 ≤ Bf ∧ ∀ B : ℝ, Bf ≤ B →
    (∀ ζm : ℝ, (⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ : Pair_Wt).OK) ∧
    ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 γ 𝔟 ρ V ϖ : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (r i₂ : ℕ) (M ζm F j : ℝ) (α : Type) (Ws : α → Pair_Wt) (w : α)
      (P Nf N : ℕ),
      let d := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      let s₁ := gridTime g (k r)
      let ζ := fun i => zetaRamp ζm s₁ (gridTime g i)
      let A := fun i => pairCap B (pair_K 𝔪 m) s₁ j (gridTime g i)
      Ws w = ⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ → 0 ≤ ζm →
      Pair_Num a CM C K₀ (pair_K 𝔪 m) M V ϖ F p N →
      g.mesh ≤ 10 / p → gridTime g (k (r + 1)) - s₁ ≤ P * (20 / p) →
      (gridTime g (k (r + 1)) - s₁) * F ≤ Nf → j ≤ s₁ →
      Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ ϖ (k r) i₂ →
      (∀ x, pair_tOK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) r (pair_fam 𝔪 γ m g k Ws P Nf N F j r x) ω) →
      (∀ i, k r ≤ i → i ≤ i₂ → Pair_State (d i) C₀ a M δ (ζ i) b p CM (κ * A i)) →
      (∀ i, k r ≤ i → i < i₂ → Pair_Low (d i) δ (ζ i) b CL) →
      MixLe (d (k r)).mass (d (k r)).C (1 / 128 * A (k r) ^ 2) →
      (∀ I J, Pair_Rect (d (k r)) 1 I → Pair_Rect (d (k r)) 1 J → MixLe (d (k r)).mass
        (((pair_W δ (ζ (k r)) b p (rhoPair (d (k r)) I J) : ℝ) : ℂ) •
          (restr J * (d (k r)).C * restr I)) (1 / 128 * A (k r) ^ (2.2 : ℝ))) →
      (∀ i, k r ≤ i → i < i₂ → PairLine (d i) (pair_W δ (ζ i) b p) (A i)) →
      PairLine (d i₂) (pair_W δ (ζ i₂) b p) (A i₂) := by
  set R : ℝ := Real.exp 20 with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (by norm_num)
  have hR20 : 20 ≤ R := by linarith [Real.add_one_le_exp (20 : ℝ)]
  obtain ⟨C₁, hC₁, hpair⟩ := pair_run_pair C₀ CL R κ hC₀ hR1 hκ
  refine ⟨C₁, hC₁, ?_⟩
  intro p a δ CM b hp hpC ha hPar hCM
  have hE := pair_exp_gen hPar.b_pos hPar.b_lt
  have hμ := hE.pair_rows.1
  have hμ' := hE.sup
  obtain ⟨B₁, hB₁, hpair⟩ := hpair a δ CM b _ _ ha hPar.δ_pos hCM hE
  obtain ⟨Cg, B₂, hCg, hB₂, hglob⟩ := pair_run_global C₀ a δ CM R κ p hC₀ ha hR1 hκ hPar.δ_pos hCM
    hPar.k_ge
  obtain ⟨B₃, hB₃, hexp⟩ := hE.pair_run_exponent_global Cg 20 14 hCg
  refine ⟨Cg, max B₁ (max B₂ B₃), hB₁.trans (le_max_left _ _), fun B hB => ?_⟩
  have hBB1 : B₁ ≤ B := (le_max_left _ _).trans hB
  have hBB2 : B₂ ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have hBB3 : B₃ ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  have hB1 : 1 ≤ B := hB₁.trans hBB1
  refine ⟨fun ζm => ⟨hC₁, hCg, by change 1 ≤ p; omega, hpC, hB1, hμ.le, hμ'.le,
    fun A K T q hA hK hT hTT hq => hexp A K T q (hBB3.trans hA) hK hT hTT hq⟩, fun C hC => ?_⟩
  set C' := max C (16 * (B + 1)) with hC'
  have hC'1 : 1 ≤ C' := hC.trans (le_max_left _ _)
  obtain ⟨K₁, hK₁, hpair⟩ := hpair C' hC'1
  obtain ⟨K₂, hK₂, hglob⟩ := hglob C' hC'1
  refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
  intro l _ n Ωs _ E 𝔪 γ 𝔟 ρ V ϖ m g ℰ k ω r i₂ M ζm F j α Ws w P Nf N d s₁ ζ A hw hζm hNum hmesh hP
    hNf hj hrun hT hS hL hs1 hs2 hline
  -- the scale
  set K := pair_K 𝔪 m with hKd
  have hKK := hNum.K_ge
  have hdm : ∀ i, (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).m = K := fun i => by
    rw [(pair_ds_size E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).1, hKd, pair_K_eq]
  have hK1 : 1 ≤ K := (hK₁.trans (le_max_left _ _)).trans hKK
  have hlogK := Real.log_nonneg hK1
  have hlM : 1 + Real.log M ≤ C' * (1 + Real.log K) :=
    hNum.logM.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hbins : (1 + N : ℝ) ≤ C' * (1 + Real.log K) :=
    hNum.bins.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hp0 : (0 : ℝ) < p := by have : 0 < p := by omega
                               exact_mod_cast this
  have hp200 : (200 : ℝ) ≤ p := by exact_mod_cast hp
  have hϖ := hNum.err_nonneg
  have hfar : 1 ≤ pair_far M a CM := by
    have hM1 : 1 ≤ M ^ a := Real.one_le_rpow (hS (k r) le_rfl hrun.lt.le).M_gt.le ha.le
    unfold pair_far
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hM1)
  have hF0 : 0 < F := by have := hNum.mesh; linarith
  have hvb := pair_one_le_vb N
  -- the allowance
  have hcap : ∀ i, pair_Au 𝔪 m g k ⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ j r (gridTime g i) = A i :=
    fun i => by simp only [pair_Au, min_eq_left hj, A, s₁]
  have hA1 : ∀ i, B ≤ A i := fun i => pair_floor_le_cap (by linarith) (by linarith)
  have hA2 : ∀ i, k r ≤ i → A i ≤ C' * K ^ (0.17 : ℝ) := fun i hi => by
    have h := stb_time_mono g hi
    exact (pair_cap_le (by linarith) hK1 h (hj.trans h)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))
  have hA3 : ∀ i i', i ≤ i' → A i' ≤ A i ∧
      A i ≤ Real.exp (0.0095 * (gridTime g i' - gridTime g i)) * A i' := fun i i' h =>
    pair_cap_rate (by linarith) (by linarith) (stb_time_mono g h)
  -- the common facts of a window
  have hwin : ∀ i₀, k r ≤ i₀ → i₀ < i₂ → gridTime g i₂ - gridTime g i₀ ≤ 20 →
      Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r V ϖ ϖ i₀ i₂ ∧
      Pair_Window (pairRun_ds E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀) (i₂ - i₀) C₀ a M δ b
        (fun q => ζ (i₀ + q)) p CM (κ * A i₀) R ∧
      (∀ q < i₂ - i₀, Pair_Low (d (i₀ + q)) δ (ζ (i₀ + q)) b CL) ∧
      (∀ z, (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ (d i₀).mass z) ∧
      pair_far M a CM * (2 * V ^ 2 * (ϖ + ϖ * (gridTime g i₂ - gridTime g i₀)) * pair_vb N) ≤
        1 / 1600000 := by
    intro i₀ h1 h2 h3
    have hrun' := hrun.pair_later h1 h2
    refine ⟨hrun', hrun'.pair_window (fun q hq => ?_) (fun q hq => ?_)
      (Real.exp_le_exp.2 h3), fun q hq => hL (i₀ + q) (by omega) (by omega), fun z => ?_, ?_⟩
    · refine { hPar with ζ_nonneg := ?_, ζ_le := min_le_left _ _ }
      exact le_min zero_le_one (mul_nonneg hζm (Real.exp_pos _).le)
    · exact (hS (i₀ + q) (by omega) (by omega)).pair_mono
        (mul_le_mul_of_nonneg_left (hA3 i₀ (i₀ + q) (by omega)).1 (by linarith))
    · exact hNum.mass.trans ((hS i₀ h1 h2.le).size.2.1 z).1
    · refine le_trans ?_ hNum.err
      gcongr
  -- the start and the length of a window
  have hstart : ∀ step : ℝ, 0 < step → step ≤ 10 → 20 / (p : ℝ) ≤ step →
      ∃ x : Fin (P + 1), let i₀ := pair_node g k r (x * step)
        k r ≤ i₀ ∧ i₀ < i₂ ∧ gridTime g i₂ - gridTime g i₀ ≤ 2 * step ∧
          (i₀ = k r ∨ step / 2 ≤ gridTime g i₂ - gridTime g i₀) := by
    intro step h1 h2 h3
    have e1 : 20 / (p : ℝ) = 2 * (10 / p) := by ring
    obtain ⟨x, hx1, hx2, hx3⟩ := pair_window_start (g := g) (k := k) (r := r) (i₂ := i₂) (P := P) h1
      (hmesh.trans (by linarith)) hrun.lt.le hrun.stop
      (hP.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg P)))
    refine ⟨x, (pair_node_mem hrun.mono _).1, ?_, hx2, hx3⟩
    rcases hx3 with h4 | h4
    · rw [h4]; exact hrun.lt
    · refine lt_of_le_of_ne hx1 fun h5 => ?_
      rw [h5, sub_self] at h4
      linarith
  have hp20 : 20 / (p : ℝ) ≤ 10 := by rw [div_le_iff₀ hp0]; linarith
  refine ⟨?_, ?_⟩
  · -- the global bound
    by_contra hcon
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hstart 10 (by norm_num) le_rfl hp20
    set i₀ := pair_node g k r (x * 10) with hi₀
    obtain ⟨hr, hW, hLo, hN, herr⟩ := hwin i₀ hx1 hx2 (by linarith)
    have h7 : ∃ ra : ℝ, (ra ≤ 1 / 2 ∨ ra ≤ 1 ∧ 2 ≤ gridTime g i₂ - gridTime g i₀) ∧
        MixLe (d i₀).mass (d i₀).C (ra * A i₀ ^ 2) := by
      rcases hx4 with h | h
      · refine ⟨1 / 128, Or.inl (by norm_num), ?_⟩
        rw [h]; exact hs1
      · refine ⟨1, Or.inr ⟨le_rfl, by linarith⟩, ?_⟩
        rw [one_mul]; exact (hline i₀ hx1 hx2).1
    obtain ⟨ra, hra, hinit⟩ := h7
    have herr' : 2 * V ^ 2 * (ϖ + ϖ * (gridTime g i₂ - gridTime g i₀)) * pair_vb N ≤
        1 / 1600000 := by
      refine le_trans (le_mul_of_one_le_left ?_ hfar) herr
      have : 0 ≤ gridTime g i₂ - gridTime g i₀ := sub_nonneg.2 (stb_time_mono g hx2.le)
      positivity
    have hAu := hcap i₀
    set W : Pair_Wt := ⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ with hWd
    set Au := pair_Au 𝔪 m g k W j r (gridTime g i₀) with hAud
    obtain ⟨-, I, hI, J, hJ, hbig⟩ := hglob l E 𝔪 γ 𝔟 ρ V ϖ ϖ m g ℰ k ω r i₀ i₂ M b CL (pair_mu b)
      (fun q => ζ (i₀ + q)) (κ * A i₀) Au (A i₂) ra N K (hdm i₀) hr hW hLo (by linarith) hμ.le
      hμ'.le
      (hAu ▸ hBB2.trans (hA1 i₀)) (by linarith [hA1 i₂]) (by rw [hAu])
      (hAu ▸ (hA3 i₀ i₂ hx2.le).2) hra ((le_max_right _ _).trans hKK) (hAu ▸ hA2 i₀ hx1) hlM hbins
      hN herr' (hAu ▸ hinit) hcon
    have ht := hT (w, true, x, 0, ⟨I, hI⟩, ⟨J, hJ⟩)
    simp only [pair_fam, hw] at ht
    have h8 := Pair_Run.pair_test_lt (T := pair_glob 𝔪 m g k W N j r i₀ I J) hr ht
      (B := 4 * (Cg * Au ^ 8 / K * (gridTime g i₂ - gridTime g i₀))) (by
        simp only [pair_glob]
        have h9 : 0 < Au := by linarith [hA1 i₀]
        have h10 : 0 < K := by linarith
        gcongr
        linarith)
    exact absurd (hbig.trans_lt h8) (lt_irrefl _)
  · -- the pairs of rectangles
    intro x₀ y₀ a₁ b₁ a₂ b₂ g1 g2 g3 g4
    by_contra hcon
    set I := rect x₀ a₁ b₁ with hI
    set J := rect y₀ a₂ b₂ with hJ
    have hstep : 0 < 20 / (p : ℝ) := by positivity
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hstart (20 / p) hstep hp20 le_rfl
    set i₀ := pair_node g k r (x * (20 / p)) with hi₀
    have hT40 : p * (gridTime g i₂ - gridTime g i₀) ≤ 40 := by
      calc _ ≤ (p : ℝ) * (2 * (20 / p)) := by gcongr
        _ = 40 := by field_simp; norm_num
    obtain ⟨hr, hW, hLo, hN, herr⟩ := hwin i₀ hx1 hx2 (by linarith)
    obtain ⟨e, he1, he2⟩ := pair_mesh_point (F := F) (s₁ := s₁) (s := gridTime g i₂)
      (L := gridTime g (k (r + 1)) - s₁) (Nf := Nf) hF0 (stb_time_mono g hrun.lt.le)
      (by have := stb_time_mono g hrun.stop; linarith) hNf
    set f := s₁ + e / F with hf
    have hmF := hNum.mesh
    have hpF : p * (1 / F) ≤ 1 := by
      rw [mul_one_div, div_le_one hF0]; linarith
    have hkf : p * (f - gridTime g i₀) ≤ 100 := by
      have : p * (f - gridTime g i₀) ≤ p * (gridTime g i₂ - gridTime g i₀) + p * (1 / F) := by
        rw [← mul_add]; gcongr; linarith
      linarith
    have hmesh' : (f - gridTime g i₂) / 2 * (p + pair_far M a CM) ≤ 1 / 101 := by
      have h1 : f - gridTime g i₂ ≤ 1 / F := by linarith
      calc _ ≤ 1 / F / 2 * (2 * F / 101) := by
            gcongr
            rw [le_div_iff₀ (by norm_num)]; linarith
        _ = 1 / 101 := by field_simp
    have h7 : ∃ ra : ℝ, 0 ≤ ra ∧ (ra ≤ 1 / 128 ∨ ra ≤ 1 ∧ 10 ≤ p * (f - gridTime g i₀)) ∧
        ∀ I' J', Pair_Rect (d i₀) 1 I' → Pair_Rect (d i₀) 1 J' → MixLe (d i₀).mass
          (((pair_W δ (ζ i₀) b p (rhoPair (d i₀) I' J') : ℝ) : ℂ) •
            (restr J' * (d i₀).C * restr I')) (ra * A i₀ ^ (2.2 : ℝ)) := by
      rcases hx4 with h | h
      · refine ⟨1 / 128, by norm_num, Or.inl le_rfl, ?_⟩
        rw [h]; exact hs2
      · refine ⟨1, zero_le_one, Or.inr ⟨le_rfl, ?_⟩, ?_⟩
        · calc (10 : ℝ) = p * (20 / p / 2) := by field_simp; norm_num
            _ ≤ p * (f - gridTime g i₀) := by gcongr; linarith
        · rintro I' J' ⟨u₁, v₁, v₂, q1, q2, rfl⟩ ⟨u₂, v₃, v₄, q3, q4, rfl⟩
          rw [one_mul]; exact (hline i₀ hx1 hx2).2 u₁ u₂ v₁ v₂ v₃ v₄ q1 q2 q3 q4
    obtain ⟨ra, hra0, hra, hinit⟩ := h7
    have hAu := hcap i₀
    set W : Pair_Wt := ⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ with hWd
    set Au := pair_Au 𝔪 m g k W j r (gridTime g i₀) with hAud
    obtain ⟨-, hbig⟩ := hpair l E 𝔪 γ 𝔟 ρ V ϖ ϖ m g ℰ k ω r i₀ i₂ M ζm s₁ (κ * A i₀) Au (A i₂)
      ra f p
      N I J K (hdm i₀) hr hW hLo he1 (by linarith) hζm hp hkf hmesh' (hAu ▸ hBB1.trans (hA1 i₀))
      (by linarith [hA1 i₂]) (by rw [hAu]) (hAu ▸ (hA3 i₀ i₂ hx2.le).2) hra0 hra
      ((le_max_left _ _).trans hKK) (hAu ▸ hA2 i₀ hx1) hlM hbins hNum.pow hN
      (herr.trans (by norm_num)) (hAu ▸ hinit)
      ⟨x₀, a₁, b₁, g1, g2, rfl⟩ ⟨y₀, a₂, b₂, g3, g4, rfl⟩ hcon
    have ht := hT (w, false, x, e, ⟨I, pair_rect_mem_list _ _ _⟩, ⟨J, pair_rect_mem_list _ _ _⟩)
    simp only [pair_fam, hw] at ht
    have h8 := Pair_Run.pair_test_lt (T := pair_loc 𝔪 γ m g k W N j r i₀ f I J) hr ht
      (B := 4 * (C₁ * (Au ^ (2.2 : ℝ)) ^ 2 / ⌊K / Au ^ pair_mu b⌋₊ *
        (gridTime g i₂ - gridTime g i₀))) (by
        simp only [pair_loc]
        have h9 : 0 < Au := by linarith [hA1 i₀]
        gcongr
        rw [le_div_iff₀ hp0]; linarith)
    simp only [pair_loc, pair_test_ref E 𝔪 γ 𝔟 ρ m g ℰ k ω r i₀] at h8
    exact absurd (hbig.trans_lt h8) (lt_irrefl _)

end

section

variable {l : ℕ} [NeZero l] {n : ℕ}

/-- On a good draw every step of the grid lies in the step ball, and its remainder is at most
`l^{−2A}` per unit time on a mesh that is fine after `A`. -/
theorem pair_stp {aρ 𝔪 γ At : ℝ} (h𝔪 : 1 ≤ 𝔪) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1) (haρ : 19 ≤ aρ)
    (hAt : 0 ≤ At)
    (hl0 : 4000 ≤ (l : ℝ) ^ 2) (hl : 2 * fixed_C₁ < (l : ℝ) ^ 2) {g : GridNodes n}
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (fixed_A₁ + At + aρ + 40))))
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hi : i < n) :
    fixed_Stp γ (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) (((l : ℝ) ^ 2) ^ (-At)) g ω i := by
  have hC1 : 1 ≤ fixed_C₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hL0 : 0 < (l : ℝ) ^ 2 := by linarith
  have h1 := rowNode_steps g ω (𝔪 := 𝔪) (γ := γ) (L := (l : ℝ) ^ 2) (K := 1) (C₁ := fixed_C₁)
    (A₁ := fixed_A₁ + At) (aρ := aρ) h𝔪 hγ hγ𝔪 hL1 one_pos (by linarith) (by linarith) haρ
    (by linarith) (by rw [Real.one_rpow]; linarith) hmesh i hi
  rw [one_mul] at h1
  intro hd
  obtain ⟨-, h2, h3⟩ := h1 hd
  have hΔ : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hC0 : 0 < fixed_C₁ := by linarith
  refine ⟨h2.trans_le ?_, ?_⟩
  · have h4 : ((l : ℝ) ^ 2) ^ (-(fixed_A₁ + At)) ≤ ((l : ℝ) ^ 2) ^ (-fixed_A₁) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    gcongr
  · set X := ‖gridX g γ (i + 1) ω - gridX g γ i ω‖ ^ 3 +
      (gridTime g (i + 1) - gridTime g i) ^ (3 / 2 : ℝ) with hX
    have hp : 0 < ((l : ℝ) ^ 2) ^ At := Real.rpow_pos_of_pos hL0 _
    have h4 : ((l : ℝ) ^ 2) ^ (-(3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    rw [Real.rpow_add hL0] at h3
    have h5 : fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁ * X * ((l : ℝ) ^ 2) ^ At ≤
        gridTime g (i + 1) - gridTime g i := by
      calc _ = fixed_C₁ * (((l : ℝ) ^ 2) ^ fixed_A₁ * ((l : ℝ) ^ 2) ^ At) * X := by ring
        _ ≤ _ := h3.trans (mul_le_of_le_one_left hΔ h4)
    rw [Real.rpow_neg hL0.le, inv_mul_eq_div, le_div_iff₀ hp]
    exact h5

/-- The hypotheses on a path over a window from the start of a stage, from the sizes of the
environment `fixed_Env` with `V = l²`, the nodes before `i₂`, the steps, and the tests. -/
theorem pair_run_of_env {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    {E 𝔪 γ 𝔟 ρ L₀ Θ ϖ ϖ₀ tol₀ Cp CP vlo vhi : ℝ} {R Ns : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {r i₂ : ℕ}
    (h : fixed_Env 𝔪 γ 𝔟 ρ m g k Ns l L₀ Θ ((l : ℝ) ^ 2) ϖ₀ tol₀ Cp CP vlo vhi R) (hY : 0 < m.im)
    (hr : r < Ns) (h1 : k r < i₂) (h2 : i₂ ≤ k (r + 1)) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hsome : ∀ i, k r ≤ i → i < i₂ → (stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i).isSome)
    (hgood : ∀ i, k r ≤ i → i < i₂ → fixed_Good m (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i))
    (hstp : ∀ i < n, fixed_Stp γ ρ ((l : ℝ) ^ 2) ϖ g ω i)
    (ht : StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ)) []
      [fixed_X 0] 1 ϖ ω r) :
    Pair_Run E 𝔪 γ 𝔟 ρ m g ℰ k ω r ((l : ℝ) ^ 2) ϖ ϖ (k r) i₂ := by
  have h3 : i₂ ≤ k Ns := h2.trans (h.hk.monotone hr)
  exact
    { sym := hs
      mono := h.hk
      h𝔪 := h.h𝔪
      hγ := h.hγ
      hγ𝔪 := h.hγ𝔪
      hY := hY
      h𝔟 := h.h𝔟
      start := le_rfl
      lt := h1
      stop := h2
      le_n := h3.trans h.hN
      V_Y := h.hVY
      Y_V := h.hYV
      l_V := h.hlV
      β_V := fun i hi => h.hβV i (hi.le.trans h3)
      m_V := h.hVm
      ρ_pos := h.hρ
      ρ_le := h.hρW
      some := hsome
      good := hgood
      stp := fun i _ hi => hstp i (hi.trans_le (h3.trans h.hN))
      tests := ht }

end

/-! ### The probability of the tests -/

section

/-- The second-order sums of the resolvent: their rate on a fine mesh. -/
private theorem pairTestsProb_chaos {L C A At 𝔪 γ DS μ : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔪L : 𝔪 ≤ L) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hC0 : 0 < C)
    (hC : 1536 * C ^ 2 ≤ 𝔪) (hDS : 0 ≤ DS) (hμ : μ ≤ L ^ (-(2 * A + 2 * At + 5 + DS))) :
    L ^ 2 * (8 * (γ * μ * γ * L ^ 2 * (C * L ^ A) ^ 2) / (L ^ (-At)) ^ 2) ≤
      𝔪 ^ (-DS) / 192 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hL1 : 1 ≤ L := h𝔪.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have hp : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hq : 0 < L ^ (-At) := Real.rpow_pos_of_pos hL0 _
  have hpD : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
  have hp5 : 0 < L ^ (-(2 * A + 2 * At + 5 + DS)) := Real.rpow_pos_of_pos hL0 _
  have h1 : γ * μ * γ ≤ L ^ (-(2 * A + 2 * At + 5 + DS)) := by
    calc _ ≤ γ * L ^ (-(2 * A + 2 * At + 5 + DS)) * γ := by gcongr
      _ ≤ 1 * L ^ (-(2 * A + 2 * At + 5 + DS)) * 1 := by gcongr
      _ = _ := by ring
  have e : L ^ 2 * L ^ 2 * (L ^ A) ^ 2 / (L ^ (-At)) ^ 2 * L ^ (-(2 * A + 2 * At + 5 + DS)) =
      L⁻¹ * L ^ (-DS) := by
    have e2 : (L ^ (-At)) ^ 2 = (L ^ (2 * At))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]
      congr 1; push_cast; ring
    rw [e2, div_inv_eq_mul, ← Real.rpow_natCast (L ^ A), ← Real.rpow_mul hL0.le,
      ← Real.rpow_natCast L, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0,
      ← Real.rpow_add hL0, ← Real.rpow_neg_one, ← Real.rpow_add hL0]
    congr 1; push_cast; ring
  have h4 : L ^ (-DS) ≤ 𝔪 ^ (-DS) := Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪L (by linarith)
  calc _ ≤ L ^ 2 * (8 * (L ^ (-(2 * A + 2 * At + 5 + DS)) * L ^ 2 * (C * L ^ A) ^ 2) /
        (L ^ (-At)) ^ 2) := by gcongr
    _ = 8 * C ^ 2 * (L ^ 2 * L ^ 2 * (L ^ A) ^ 2 / (L ^ (-At)) ^ 2 *
          L ^ (-(2 * A + 2 * At + 5 + DS))) := by ring
    _ = 8 * C ^ 2 * (L⁻¹ * L ^ (-DS)) := by rw [e]
    _ ≤ 8 * C ^ 2 * (𝔪⁻¹ * 𝔪 ^ (-DS)) := by gcongr
    _ = 8 * C ^ 2 / 𝔪 * 𝔪 ^ (-DS) := by ring
    _ ≤ 1 / 192 * 𝔪 ^ (-DS) := by
        refine mul_le_mul_of_nonneg_right ?_ hpD.le
        rw [div_le_iff₀ h𝔪0]; linarith
    _ = _ := by ring

/-- The union over the polynomial list: `e^{−𝔪^{1/8}}` beats every power of `𝔪`. -/
private theorem pairTestsProb_union (D c DS : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ 𝔪 : ℝ in atTop, c * 𝔪 ^ D * (4 * Real.exp (-(𝔪 ^ (1 / 8 : ℝ)))) ≤ 𝔪 ^ (-DS) / 192 := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (8 * (D + DS)) 1 one_pos).comp
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num))
  have h2 := h1.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / (768 * (c + 1)) by positivity))
  filter_upwards [h2, eventually_gt_atTop (0 : ℝ)] with 𝔪 h3 h𝔪
  simp only [Function.comp_apply, neg_mul, one_mul] at h3
  rw [← Real.rpow_mul h𝔪.le, show 1 / 8 * (8 * (D + DS)) = D + DS by ring, Real.rpow_add h𝔪] at h3
  have hp : 0 < 𝔪 ^ DS := Real.rpow_pos_of_pos h𝔪 _
  have hq : 0 < 𝔪 ^ D * 𝔪 ^ DS * Real.exp (-(𝔪 ^ (1 / 8 : ℝ))) := by positivity
  rw [Real.rpow_neg h𝔪.le, le_div_iff₀ (by norm_num), ← one_div (𝔪 ^ DS), le_div_iff₀ hp]
  rw [le_div_iff₀ (by positivity)] at h3
  calc _ = 768 * c * (𝔪 ^ D * 𝔪 ^ DS * Real.exp (-(𝔪 ^ (1 / 8 : ℝ)))) := by ring
    _ ≤ 768 * (c + 1) * (𝔪 ^ D * 𝔪 ^ DS * Real.exp (-(𝔪 ^ (1 / 8 : ℝ)))) := by gcongr; linarith
    _ ≤ 1 := by linarith

end

section

/-- §18.3 [sec:mixture]: the pair tests of a finite family of weights are causal in the
corrections, measurable for the past at the end of their stage, and fail with conditional
probability at most `𝔪^{−D_*}/64`. The windows start every `10` (global) and every `20/k` (pairs),
the mesh points `f` have the spacing `𝔪^{−Q}`, and the second-order sums of the resolvent are at
most `l^{−2A}`. The mesh of the grid is fine after `A`; `𝔪` is large after the family, `Q`, `A` and
the stage length. The number `N` of bins and the first stage start `j` of the tests are free. -/
theorem pair_tests_prob (c₀ C₀ Ab B₀ DS L₀ Q At : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hDS : 0 ≤ DS) (hL₀ : 1 ≤ L₀) (hQ : 0 ≤ Q) (hAt : 0 ≤ At) {α : Type} [Finite α]
    (W : α → Pair_Wt) (hW : ∀ a, (W a).OK) (P : ℕ) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ γ 𝔟 : ℝ, 0 < γ → γ * 𝔪 ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ * (2 + Real.log 𝔪) →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (Pr : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (Pr k)] (g : GridNodes n)
      (E aρ CJ Cc Ag j : ℝ) (Ns N : ℕ) (k : ℕ → ℕ),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) Ns k → 19 ≤ aρ →
      StepTestsE (l := l) 𝔪 DS Pr k Ns
        (CorrHyp E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k Ns CJ Cc)
        (pair_T E 𝔪 γ 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k
          (pair_fam 𝔪 γ m g k W P ⌈2 * L₀ * 𝔪 ^ Q⌉₊ N (𝔪 ^ Q) j) (((l : ℝ) ^ 2) ^ (-At))) := by
  have := Fintype.ofFinite α
  have hC1 : 1 ≤ fixed_C₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ := Anderson2D.Stage.fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  obtain ⟨K₀, hK₀, hfam⟩ := pair_fam_ok hW
  set Kc : ℝ := max (max (max (10 ^ 6 * (Real.exp (2 * L₀) * (1 * ((1 + 0) * (1 + fixed_CW)))))
    (2 * C₀)) (max (1 / c₀) (10 ^ 6))) (1024 * (8 * B₀ + 281)) with hKc
  have hKc1 : 10 ^ 6 * (Real.exp (2 * L₀) * (1 * ((1 + 0) * (1 + fixed_CW)))) ≤ Kc :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hKc2 : 2 * C₀ ≤ Kc := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hKc3 : 1 / c₀ ≤ Kc := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKc4 : 10 ^ 6 ≤ Kc := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKc5 : 1024 * (8 * B₀ + 281) ≤ Kc := le_max_right _ _
  set cu : ℝ := Fintype.card α * (2 * ((P + 1) * ((2 * L₀ + 2) * 16))) with hcu
  have hcu0 : 0 ≤ cu := by positivity
  refine ⟨2 * fixed_A₁ + 2 * At + 5 + DS, ?_⟩
  filter_upwards [fixed_size Ab Kc hAb (le_trans (by norm_num) hKc4), pair_K_large C₀ hC₀,
    eventually_ge_atTop (K₀ ^ 2), eventually_ge_atTop (1536 * fixed_C₁ ^ 2),
    eventually_ge_atTop (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)), eventually_ge_atTop (16 : ℝ),
    pairTestsProb_union (Q + 8 * (B₀ + 1)) cu DS hcu0]
    with 𝔪 hsize hKl hK₀𝔪 hC₁𝔪 hC12 h16 hun
  intro γ 𝔟 hγ hγ𝔪 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl63 hlB m hYlo hYhi hre n Ωs _ Pr _ g E aρ CJ Cc Ag j
    Ns N k hAg hmesh
    hdiv haρ
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le h𝔪1).trans hγ𝔪
  have hL64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = 𝔪 ^ 63 * 𝔪 := pow_succ 𝔪 63
      _ ≤ γ * (l : ℝ) ^ 2 * 𝔪 := mul_le_mul_of_nonneg_right hl63 h𝔪0.le
      _ = γ * 𝔪 * (l : ℝ) ^ 2 := by ring
      _ ≤ 1 * (l : ℝ) ^ 2 := by gcongr
      _ = _ := one_mul _
  have hB₀ : 0 ≤ B₀ := by
    have hl32 : 𝔪 ^ 32 ≤ (l : ℝ) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg l) ?_
      rwa [← pow_mul]
    have h1 : 𝔪 ^ ((32 : ℕ) : ℝ) ≤ 𝔪 ^ (B₀ + 1) := by
      rw [Real.rpow_natCast]; exact hl32.trans hlB
    have h2 := (Real.rpow_le_rpow_left_iff (by linarith : 1 < 𝔪)).1 h1
    push_cast at h2
    linarith
  have h := fixed_env (Cp := 1) (CP := 0) hc₀ hC₀ hL₀ haρ le_rfl le_rfl
    (hsize 𝔟 h𝔟0 h𝔟2 h𝔪𝔟) hKc1 hKc2 hKc3 hKc4 hKc5 hB₀ hγ hγ𝔪 hl63 hlB hYlo hYhi hre hdiv
  have hk := h.hk
  have h𝔪L : 𝔪 ≤ (l : ℝ) ^ 2 := (le_self_pow₀ h𝔪1 (by norm_num)).trans hL64
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := h𝔪1.trans h𝔪L
  have hL0 : 0 < (l : ℝ) ^ 2 := by linarith
  have hmesh' : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(2 * fixed_A₁ + 2 * At + 5 + DS)) :=
    hmesh.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hK := hKl m hY hYhi
  have hK₀K : K₀ ≤ pair_K 𝔪 m := by
    refine le_trans ?_ hK
    calc K₀ = (K₀ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hK₀𝔪 (by norm_num)
  set Nf := ⌈2 * L₀ * 𝔪 ^ Q⌉₊ with hNf
  have hTs := fun r (a : Pair_Ix α P Nf l) =>
    hfam (γ := γ) (g := g) (k := k) P Nf N (𝔪 ^ Q) j r a hk hK₀K
  refine ⟨pair_causal E 𝔪 γ 𝔟 _ m g k hk _ (fun r a => (hTs r a).1) _, fun ℰ hℰ => ?_⟩
  have hs := hℰ.1.1
  have hme := hℰ.1.2
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  have hloc : ∀ r < Ns, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
      k r ≤ i → i < k r + stageStop (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i Z a b)
        (gridX g γ i ω) ∧
      ∀ y y' : Site l, ‖stageHess (stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i)
        (gridX g γ i ω) a b y y'‖ ≤ fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁ := by
    intro r hr ω i h1 h2 a b
    have hkk := hk (Nat.lt_add_one r)
    have hτ := stepTestProb_stop_le (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r
    have h2' : i < k (r + 1) := by omega
    have hOK := stepTestProb_stop_ok (fixed_OK E 𝔪 γ 𝔟 ρ m g k (oneCell ℰ) ω) k r (r := i - k r)
      (by omega)
    rw [show k r + (i - k r) = i by omega] at hOK
    obtain ⟨hsome, hgood⟩ := hOK
    rw [stageRoot_eq_E, hcE, ← stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i h1 h2'] at hsome
    rw [stageData_eq_E, hcE, ← stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i h1 h2'] at hgood
    have h3 := fixed_runStep_at l E 𝔪 γ 𝔟 ρ ((l : ℝ) ^ 2) m g ℰ k ω r i hs hk h𝔪0 hγ hY h.h𝔟 h1 h2'
      h.hVY h.hYV
      h.hlV (h.hβV i (h2'.le.trans (hk.monotone hr))) h.hVm h.hρ h.hρW hsome hgood
    have h4 := h3.2.1 0 le_rfl a b
    rw [stageObsFn_eq_E, hcE]
    exact ⟨h4.1, h4.2.1⟩
  refine ⟨fun r hr => pair_T_meas hk hY.ne' hme r fun ω i h1 h2 a b => (hloc r hr ω i h1 h2 a b).1,
    fun r hr => ?_⟩
  refine stb_jfb_le ?_ (pair_T_fail Pr hk hY.ne' hγ h𝔪0 (Real.rpow_pos_of_pos hL0 _) hme r
    (K := fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁) (M := γ * g.mesh)
    (fun i => stb_stepVar_mesh g hγ.le i) (by positivity)
    (fun ω i h1 h2 a b => (hloc r hr ω i h1 h2 a b).1)
    (fun ω i h1 h2 a b y y' => (hloc r hr ω i h1 h2 a b).2 y y') (hTs r))
  have hdraw : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
      Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 192 := by
    refine (stb_rate_draw (l := l) g hγ hγ𝔪 h𝔪1 (DS := DS + 1)
      (hC12.trans (le_self_pow₀ h𝔪1 (by norm_num))) h𝔪L hmesh' (by linarith)
      (by linarith) _ _).trans ?_
    have h1 : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
      rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h1, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (192 : ℝ) ≤ 𝔪 * 12 by linarith)
      (Real.rpow_nonneg h𝔪0.le (-DS))
    linarith
  have hchaos :=
    pairTestsProb_chaos (L := (l : ℝ) ^ 2) (A := fixed_A₁) (At := At) (C := fixed_C₁) h𝔪1 h𝔪L
    hγ hγ1 (by linarith) hC₁𝔪 hDS hmesh'
  have hunion : (Fintype.card (Pair_Ix α P Nf l) : ℝ) *
      (4 * Real.exp (-(pair_K 𝔪 m ^ (0.25 : ℝ)))) ≤ 𝔪 ^ (-DS) / 192 := by
    refine le_trans ?_ hun
    have hQ1 : 1 ≤ 𝔪 ^ Q := Real.one_le_rpow h𝔪1 hQ
    have h1 : (Nf + 1 : ℝ) ≤ (2 * L₀ + 2) * 𝔪 ^ Q := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * L₀ * 𝔪 ^ Q)).le
      linarith
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast NeZero.pos l
    have h2 : ((l : ℝ) ^ 2 * (l + 1) ^ 2) ^ 2 ≤ 16 * 𝔪 ^ (8 * (B₀ + 1)) := by
      calc _ ≤ ((l : ℝ) ^ 2 * (l + l) ^ 2) ^ 2 := by gcongr
        _ = 16 * (l : ℝ) ^ 8 := by ring
        _ ≤ 16 * (𝔪 ^ (B₀ + 1)) ^ 8 := by gcongr
        _ = _ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
            congr 2; push_cast; ring
    have h3 : 𝔪 ^ (1 / 8 : ℝ) ≤ pair_K 𝔪 m ^ (0.25 : ℝ) := by
      calc 𝔪 ^ (1 / 8 : ℝ) = (𝔪 ^ (1 / 2 : ℝ)) ^ (0.25 : ℝ) := by
            rw [← Real.rpow_mul h𝔪0.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hK (by norm_num)
    calc _ ≤ Fintype.card α * (2 * ((P + 1) * (((2 * L₀ + 2) * 𝔪 ^ Q) *
          (16 * 𝔪 ^ (8 * (B₀ + 1)))))) * (4 * Real.exp (-(𝔪 ^ (1 / 8 : ℝ)))) := by
          refine mul_le_mul ((pair_ix_card P Nf).trans ?_) (by gcongr) (by positivity)
            (by positivity)
          gcongr
      _ = _ := by rw [Real.rpow_add h𝔪0, hcu]; ring
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := stb_card
  rw [hcard] at hdraw ⊢
  linarith

end

end AndersonEdge
