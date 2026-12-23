module

public import Anderson2D.Stage.PairTestsRun
public import Anderson2D.Stage.FixedShiftProb

/-!
# The scalar tests of the pair windows and their failure probability

The stochastic part of §14.9 of Proposition 8 [wa:prop], after (14.21) [wa:sum]. A test fixes the
start of a window, two rectangles, a weight and two thresholds; it asks that the prior weight of the
lists with a large scalar martingale and a small bracket stays below the threshold. The tests are
causal and measurable, and each fails with small conditional probability by the scalar maximal
inequality, integrated over the prior. A finite family of tests covers every window of a stage.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

/-! ### The prior and the scalar maximal inequality -/

section Prior

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- A failure bound given the past at a later node holds given the past at an earlier node. -/
theorem pair_jfb_past {P : ∀ k, Measure (Ωs k)} [∀ k, IsProbabilityMeasure (P k)]
    {i j : ℕ} (hij : i ≤ j)
    {A : Set (GridSpace (Site l) n Ωs)} {r : ℝ}
    (h : Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast j) A r) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast i) A r :=
  fun E hE => h E (gridPast_mono hij _ hE)

/-- Integration of a conditional failure bound over a prior: if each `F_a` fails with conditional
probability at most `η` and the prior weight of the `a` with `ω ∈ F_a` is at least `κ` on `V`, then
`V` has conditional probability at most `η/κ`. -/
theorem pair_jfb_prior {ι : Type*} [Fintype ι] {P : ∀ k, Measure (Ωs k)}
    [∀ k, IsProbabilityMeasure (P k)] {i : ℕ} {q : ι → ℝ} (hq : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a ≤ 1)
    {V : Set (GridSpace (Site l) n Ωs)} {F : ι → Set (GridSpace (Site l) n Ωs)} {κ η : ℝ}
    (hκ : 0 < κ) (hη : 0 ≤ η)
    (hF : ∀ a, Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast i) (F a) η)
    (hV : ∀ ω ∈ V, κ ≤ ∑ a, q a * (F a).indicator 1 ω) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast i) V (η / κ) := by
  intro E hE
  have hEm : MeasurableSet E := gridPast_le i _ hE
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  set μ := gridMeasure (ι := Site l) P with hμ
  have e : ∀ A, (μ.restrict E) A = μ (E ∩ A) := fun A => by
    rw [Measure.restrict_apply' hEm, Set.inter_comm]
  have h1 := pair_prior_union (μ.restrict E) hq hq1 (V := V) (F := F) (κ := κ)
    (η := η * μ.real E) hκ (by positivity) (fun a => by
      rw [measureReal_def, e]
      refine (ENNReal.toReal_mono ?_ (hF a E hE)).trans (le_of_eq ?_)
      · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, measureReal_def]) hV
  rw [measureReal_def, e] at h1
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E ∩ V))]
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [mul_div_right_comm, ENNReal.ofReal_mul (by positivity), measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The prior of the two lists is a probability law. -/
theorem pair_prior2_law (N m : ℕ) (I J : Finset (Site l)) :
    (∀ w, 0 ≤ pair_prior2 N m I J w) ∧ ∑ w, pair_prior2 N m I J w = 1 :=
  pair_two_law (pair_pi_nonneg (pair_prior_law I).1) (pair_pi_sum (pair_prior_law I).2)
    (pair_pi_nonneg (pair_prior_law J).1) (pair_pi_sum (pair_prior_law J).2)

end Prior

/-! ### One test -/

/-- A test of §14.9: the first node of its window, the lists (bins at most `N`, `q` draws, two
rectangles), the factor `Z`, the detected value `v`, the bound `B` of the bracket and the threshold
`κ` of the prior weight. -/
structure Pair_Test (l : ℕ) where
  /-- The first node of the window. -/
  i₀ : ℕ
  /-- The largest bin. -/
  N : ℕ
  /-- The number of draws of a list. -/
  q : ℕ
  /-- The first rectangle. -/
  I : Finset (Site l)
  /-- The second rectangle. -/
  J : Finset (Site l)
  /-- The factor of the martingale. -/
  Z : ℝ
  /-- The detected value. -/
  v : ℝ
  /-- The bound of the bracket. -/
  B : ℝ
  /-- The threshold of the prior weight. -/
  κ : ℝ

section Test

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)

/-- The coefficient of the scalar test of two lists at the stage `r`, stopped with the stage:
`Z·ȳᵀR_u(∂_yG)R_ux̄` before the stop and zero after it. -/
def pair_tc {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N)) (i : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : ℂ :=
  let d₀ := stageData E 𝔪 𝔟 ρ m g c k ω T.i₀
  pair_val d₀.mass ((T.Z : ℂ) • (pair_R d₀ * stepTestBound_B E 𝔪 𝔟 ρ m g c k
    (fixed_OK E 𝔪 𝔟 ρ m g k c) r (fixed_X 0) i y ω * pair_R d₀)) w

/-- The scalar grid martingale of a test up to the node `k₂`. -/
def pair_tm {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (k₂ : ℕ) (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N))
    (ω : GridSpace (Site l) n Ωs) : ℂ :=
  ∑ i ∈ Finset.Ico T.i₀ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) *
    ∑ y, ((drawAt ω i y : ℝ) : ℂ) * pair_tc E 𝔪 𝔟 ρ m g k c r T w i y ω

/-- The bracket of the scalar grid martingale of a test up to the node `k₂`. -/
def pair_tb {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (k₂ : ℕ) (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N))
    (ω : GridSpace (Site l) n Ωs) : ℝ :=
  ∑ i ∈ Finset.Ico T.i₀ k₂, g.stepVarN (1 / 𝔪) i *
    ∑ y, ‖pair_tc E 𝔪 𝔟 ρ m g k c r T w i y ω‖ ^ 2

open Classical in
/-- The prior weight of the lists of a test whose martingale is at least `v` with bracket at most
`B` at the node `k₂`. -/
def pair_tp {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (k₂ : ℕ) (ω : GridSpace (Site l) n Ωs) : ℝ :=
  ∑ w, if T.v ≤ ‖pair_tm E 𝔪 𝔟 ρ m g k c r T k₂ w ω‖ ∧ pair_tb E 𝔪 𝔟 ρ m g k c r T k₂ w ω ≤ T.B
    then pair_prior2 T.N T.q T.I T.J w else 0

/-- A test holds: the prior weight stays below its threshold at every node of the stage. -/
def pair_tOK {κ : Type} (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (r : ℕ) (T : Pair_Test l)
    (ω : GridSpace (Site l) n Ωs) : Prop :=
  ∀ k₂, T.i₀ ≤ k₂ → k₂ ≤ k (r + 1) → pair_tp E 𝔪 𝔟 ρ m g k c r T k₂ ω < T.κ

/-- The tests of §14.9 at the stage `r` for a finite family: bounded draws, small second-order sums
of the resolvent, and the scalar tests of the family. -/
def pair_T {α : Type} (Ts : ℕ → α → Pair_Test l) (tolχ : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (r : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) []
      [fixed_X 0] 1 tolχ ω r ∧ ∀ a, pair_tOK E 𝔪 𝔟 ρ m g k (oneCell ℰ) r (Ts r a) ω}

/-- The tests read the corrections only at the joins up to their stage. -/
theorem pair_causal {α : Type} (hk : StrictMono k) (Ts : ℕ → α → Pair_Test l)
    (h₀ : ∀ r a, k r ≤ (Ts r a).i₀) (tolχ : ℝ) :
    TestCausalE (pair_T (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ m g k Ts tolχ) := by
  intro ℰ ℰ' j ω h
  have h' : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
      (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' =>
    ⟨rfl, by funext _; exact h j' hj'⟩
  obtain ⟨-, hN⟩ := stepTestProb_node_causal E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl k hk ω j h'
  have hF := fun i hi hi' => (stepTestProb_local_causal E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl
    k hk ω j h' i hi hi').2
  have hOK : ∀ r, r < k (j + 1) - k j → (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω (k j + r) ↔
      fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ') ω (k j + r)) := fun r hr => by
    obtain ⟨h1, h2⟩ := hN (k j + r) (by omega) (by omega)
    simp only [fixed_OK, h1, h2]
  have hST := stepTestProb_stageTestOK_congr E 𝔪 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') k hk _ _ []
    [fixed_X 0] 1 tolχ ω j hOK hF
  have hstop := stepTestProb_stop_congr k j hOK
  have hB : ∀ i y, i < k (j + 1) →
      stepTestBound_B E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) j
        (fixed_X 0) i y ω =
      stepTestBound_B E 𝔪 𝔟 ρ m g (oneCell ℰ') k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ')) j
        (fixed_X 0) i y ω := by
    intro i y hi
    unfold stepTestBound_B
    rw [hstop]
    by_cases hc : k j ≤ i
    · rw [hF i hc hi]
    · simp only [hc, false_and, ↓reduceIte]
  have key : ∀ a, pair_tOK E 𝔪 𝔟 ρ m g k (oneCell ℰ) j (Ts j a) ω ↔
      pair_tOK E 𝔪 𝔟 ρ m g k (oneCell ℰ') j (Ts j a) ω := by
    intro a
    refine forall_congr' fun k₂ => forall_congr' fun _ => forall_congr' fun h2 => ?_
    have hc : ∀ w, ∀ i ∈ Finset.Ico (Ts j a).i₀ k₂, ∀ y,
        pair_tc E 𝔪 𝔟 ρ m g k (oneCell ℰ) j (Ts j a) w i y ω =
          pair_tc E 𝔪 𝔟 ρ m g k (oneCell ℰ') j (Ts j a) w i y ω := by
      intro w i hi y
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      unfold pair_tc
      rw [(hN (Ts j a).i₀ (h₀ j a) (by omega)).2, hB i y (by omega)]
    have e1 : ∀ w, pair_tm E 𝔪 𝔟 ρ m g k (oneCell ℰ) j (Ts j a) k₂ w ω =
        pair_tm E 𝔪 𝔟 ρ m g k (oneCell ℰ') j (Ts j a) k₂ w ω := fun w =>
      Finset.sum_congr rfl fun i hi => by simp only [hc w i hi]
    have e2 : ∀ w, pair_tb E 𝔪 𝔟 ρ m g k (oneCell ℰ) j (Ts j a) k₂ w ω =
        pair_tb E 𝔪 𝔟 ρ m g k (oneCell ℰ') j (Ts j a) k₂ w ω := fun w =>
      Finset.sum_congr rfl fun i hi => by simp only [hc w i hi]
    simp only [pair_tp, e1, e2]
  simp only [pair_T, Set.mem_ofPred_eq, hST, key]

variable {E 𝔪 𝔟 ρ m g k}

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The form of two lists is measurable in the masses and the matrix. -/
theorem pair_val_meas {α : Type*} [MeasurableSpace α] {N q : ℕ} {c : α → Site l → ℝ}
    {M : α → Matrix (Site l) (Site l) ℂ} (hc : ∀ x, Measurable fun a => c a x)
    (hM : Measurable M) (w : (Fin q → Pair_Label l N) × (Fin q → Pair_Label l N)) :
    Measurable fun a => pair_val (c a) (M a) w := by
  have hout : ∀ (b : Pair_Label l N) x, Measurable fun a => pair_out (c a) b x := by
    intro b x
    rcases b with _ | ⟨z, j, e⟩
    · exact measurable_const
    · by_cases hx : x = z
      · subst hx
        simp only [pair_out, Pi.single_eq_same]
        exact measurable_const.div (Complex.measurable_ofReal.comp (hc x).sqrt)
      · simp only [pair_out, Pi.single_eq_of_ne hx]
        exact measurable_const
  have hmean : ∀ (u : Fin q → Pair_Label l N) x, Measurable fun a => pair_mean (c a) u x := by
    intro u x
    simp only [pair_mean, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ => hout (u i) x)
  simp only [pair_val, dotProduct, mulVec]
  exact Finset.measurable_sum _ fun a _ => (hmean _ a).mul (Finset.measurable_sum _ fun b _ =>
    (stp_meas_matrix.1 hM a b).mul (hmean _ b))

/-- The coefficients of a test are adapted. -/
theorem pair_tc_meas {κ : Type} {c : StageCorr l (GridSpace (Site l) n Ωs) κ}
    (hk : Monotone k) (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) (r : ℕ)
    (T : Pair_Test l) (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N))
    (i : ℕ) (hi : T.i₀ ≤ i) (y : Site l) :
    Measurable[gridPast i] (pair_tc E 𝔪 𝔟 ρ m g k c r T w i y) := by
  have hB := stb_B_meas E 𝔪 𝔟 ρ m g c k (fixed_OK E 𝔪 𝔟 ρ m g k c) r hk hΦ hV hY
    (fun i => fixed_OK_meas E 𝔪 𝔟 ρ m g k c hk hΦ hV i) (fixed_borel 0) i y
  obtain ⟨-, -, hν⟩ := stageData_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV T.i₀
  have hν' := hν.mono (gridPast_mono hi) le_rfl
  have hβ : ∀ ω, (stageData E 𝔪 𝔟 ρ m g c k ω T.i₀).β =
      m.im ^ 2 * remVar (1 / 𝔪) (gridTime g T.i₀) := fun ω => by
    simp only [stageData]
    split_ifs <;> rfl
  have hm : ∀ ω, (stageData E 𝔪 𝔟 ρ m g c k ω T.i₀).m = 1 / (1 / 𝔪 * m.im) := fun ω => by
    simp only [stageData]
    split_ifs <;> rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  have hy : ∀ x, Measurable fun ω => (stageData E 𝔪 𝔟 ρ m g c k ω T.i₀).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν')
  have hmass : ∀ x, Measurable fun ω => (stageData E 𝔪 𝔟 ρ m g c k ω T.i₀).mass x := fun x => by
    simp only [RespData.mass, RespData.h, hβ, hm]
    exact measurable_const.mul ((hy x).pow_const 2)
  have hR : Measurable fun ω => pair_R (stageData E 𝔪 𝔟 ρ m g c k ω T.i₀) := by
    refine stp_meas_matrix.2 fun a b => ?_
    by_cases hab : a = b
    · subst hab
      simp only [pair_R, diagonal_apply_eq, fixed_r, hβ]
      exact Complex.measurable_ofReal.comp ((measurable_const.mul (hy a)).sqrt)
    · simp only [pair_R, diagonal_apply_ne _ hab]
      exact measurable_const
  have hM := stp_mmul (stp_mmul hR hB) hR
  have e : pair_tc E 𝔪 𝔟 ρ m g k c r T w i y = fun ω => (T.Z : ℂ) *
      pair_val (stageData E 𝔪 𝔟 ρ m g c k ω T.i₀).mass
        (pair_R (stageData E 𝔪 𝔟 ρ m g c k ω T.i₀) * stepTestBound_B E 𝔪 𝔟 ρ m g c k
          (fixed_OK E 𝔪 𝔟 ρ m g k c) r (fixed_X 0) i y ω *
          pair_R (stageData E 𝔪 𝔟 ρ m g c k ω T.i₀)) w := funext fun ω => by
    simp only [pair_tc, pair_val_smul]
  rw [e]
  exact (pair_val_meas hmass hM w).const_mul _

/-- The tests of the stage `r` are measurable for the past at the end of the stage. -/
theorem pair_T_meas {α : Type} [Finite α] (hk : StrictMono k) (hY : m.im ≠ 0)
    {Ts : ℕ → α → Pair_Test l} {tolχ : ℝ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ)
    (hreg : ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i Z a b)
        (gridX g (1 / 𝔪) i ω)) :
    MeasurableSet[gridPast (k (r + 1))] (pair_T E 𝔪 𝔟 ρ m g k Ts tolχ ℰ r) := by
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  have hOK := fun i => fixed_OK_meas E 𝔪 𝔟 ρ m g k (oneCell ℰ) hk.monotone hΦ hV i
  have h1 := stepTestProb_stageTestOK_measurable E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV hY
    (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) [] [fixed_X 0] 1 tolχ r
    (fun i hi => gridPast_mono hi.le _ (hOK i)) (by simp)
    (fun X hX => by rw [List.mem_singleton.1 hX]; exact fixed_borel 0) (by simp)
    (fun X hX => by rw [List.mem_singleton.1 hX]; exact hreg)
  have hqm := fun T w i (hi : i < k (r + 1)) (hi' : Pair_Test.i₀ T ≤ i) y =>
    (pair_tc_meas (E := E) (𝔪 := 𝔪) (𝔟 := 𝔟) (ρ := ρ) (g := g) hk.monotone hΦ hV hY r T w i hi'
      y).mono (gridPast_mono hi.le) le_rfl
  have hdm := fun i (hi : i < k (r + 1)) (y : Site l) => stp_drawAt_meas (Ωs := Ωs) hi y
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (r + 1))
  refine h1.inter (s₂ := {ω : GridSpace (Site l) n Ωs |
    ∀ a, pair_tOK E 𝔪 𝔟 ρ m g k (oneCell ℰ) r (Ts r a) ω}) ?_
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
theorem pair_tOK_fail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (hk : StrictMono k) (hY : m.im ≠ 0) (h𝔪 : 0 < 𝔪) {tolχ : ℝ}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ) (T : Pair_Test l) (h1 : k r ≤ T.i₀)
    (h2 : T.i₀ ≤ k (r + 1)) (hv : 0 ≤ T.v) (hB : 0 < T.B) (hκ : 0 < T.κ) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r))
      {ω | StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) []
        [fixed_X 0] 1 tolχ ω r ∧ ¬ pair_tOK E 𝔪 𝔟 ρ m g k (oneCell ℰ) r T ω}
      (4 * Real.exp (-(T.v / 2) ^ 2 / (2 * T.B)) / T.κ) := by
  classical
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  set x := ∑ i ∈ Finset.range n, g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) with hx
  have hσ2 : Real.sqrt T.B ^ 2 = T.B := Real.sq_sqrt hB.le
  have hone := fun w => fixed_scalar_fail P g (γ := 1 / 𝔪) (σ := Real.sqrt T.B) (t := T.v / 2)
    (x := x) hγ (Real.sqrt_pos.2 hB) (by positivity) h2
    (fun i y ω => pair_tc E 𝔪 𝔟 ρ m g k (oneCell ℰ) r T w i y ω)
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
  · by_cases his : i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r
    · right
      intro y
      have hin : ∀ i ∈ Finset.range n, 0 ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) :=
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
      have : ¬ (k r ≤ i ∧ i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r) :=
        fun h => his h.2
      simp only [pair_tc, stepTestBound_B, this, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul,
        smul_zero, pair_val, zero_mulVec, dotProduct_zero]
  · refine le_trans (le_of_eq (by ring)) hw.1

/-- The failure bound of the tests of the stage `r`: draws, second-order sums, and the scalar tests
of the family. -/
theorem pair_T_fail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    {α : Type} [Fintype α] (hk : StrictMono k) (hY : m.im ≠ 0) (h𝔪 : 0 < 𝔪)
    {Ts : ℕ → α → Pair_Test l} {tolχ : ℝ} (hχ : 0 < tolχ)
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (r : ℕ) {K M η : ℝ}
    (hM : ∀ i, g.stepVarN (1 / 𝔪) i ≤ M) (hη : 0 ≤ η)
    (hreg : ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i Z a b)
        (gridX g (1 / 𝔪) i ω))
    (hhess : ∀ ω i, k r ≤ i →
      i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i)
        (gridX g (1 / 𝔪) i ω) a b y y'‖ ≤ K)
    (hTs : ∀ a, k r ≤ (Ts r a).i₀ ∧ (Ts r a).i₀ ≤ k (r + 1) ∧ 0 ≤ (Ts r a).v ∧ 0 < (Ts r a).B ∧
      0 < (Ts r a).κ ∧
      4 * Real.exp (-((Ts r a).v / 2) ^ 2 / (2 * (Ts r a).B)) / (Ts r a).κ ≤ η) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k r))
      (pair_T E 𝔪 𝔟 ρ m g k Ts tolχ ℰ r)ᶜ
      (2 * Fintype.card (Site l) * (∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
          Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
        Fintype.card (Site l) ^ 2 *
          (8 * (M * (1 / 𝔪) * Fintype.card (Site l) ^ 2 * K ^ 2) / tolχ ^ 2) +
        Fintype.card α * η) := by
  classical
  have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ => hℰ j
  have hV : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
    measurable_const
  have hOK := fun i => fixed_OK_meas E 𝔪 𝔟 ρ m g k (oneCell ℰ) hk.monotone hΦ hV i
  have h1 := stb_stageFail P E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV hY h𝔪
    (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) hOK [] [fixed_X 0] (by simp)
    (fun X hX => by rw [List.mem_singleton.1 hX]; exact fixed_borel 0)
    (tol := 1) (tolχ := tolχ) (θ := 1)
    (T := |gridTime g (k (r + 1)) - gridTime g (k r)| + 1) (K := K) (M := M) r one_pos hχ one_pos
    (by positivity) (by linarith [le_abs_self (gridTime g (k (r + 1)) - gridTime g (k r))]) hM
    (by simp) (fun X hX => by rw [List.mem_singleton.1 hX]; exact hreg) (by simp)
    (fun X hX => by rw [List.mem_singleton.1 hX]; exact hhess)
  simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, List.length_singleton,
    Nat.cast_one, one_mul] at h1
  have hU := stb_jfb_iUnion (fun _ : α => hη) fun a => stb_jfb_le (hTs a).2.2.2.2.2
    (pair_tOK_fail (E := E) (𝔟 := 𝔟) (ρ := ρ) (g := g) (tolχ := tolχ) P hk hY h𝔪 hℰ r (Ts r a)
      (hTs a).1 (hTs a).2.1 (hTs a).2.2.1 (hTs a).2.2.2.1 (hTs a).2.2.2.2.1)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU
  have hK0 : 0 ≤ M := (stb_stepVar g (one_div_pos.2 h𝔪).le 0).1.trans (hM 0)
  refine stb_jfb_mono ?_ (stb_jfb_union ?_ (by positivity) h1 hU)
  · intro ω hω
    by_cases hst : StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) []
        [fixed_X 0] 1 tolχ ω r
    · right
      have h : ¬ ∀ a, pair_tOK E 𝔪 𝔟 ρ m g k (oneCell ℰ) r (Ts r a) ω := fun h => hω ⟨hst, h⟩
      push Not at h
      obtain ⟨a, ha⟩ := h
      exact Set.mem_iUnion.2 ⟨a, hst, ha⟩
    · exact Or.inl hst
  · have : 0 ≤ ∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
        Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    positivity

end Test

/-! ### The tests on a path of a window -/

section Path

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
variable {E 𝔪 𝔟 ρ V ϖ tolχ : ℝ} {m : ℂ} {g : GridNodes n}
  {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
  {ω : GridSpace (Site l) n Ωs} {r i₂ : ℕ} {T : Pair_Test l}

/-- Before the stop the coefficients of a test are those of the scalar grid martingale of the
window. -/
theorem Pair_Run.pair_tc_eq (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ T.i₀ i₂)
    (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N)) {i : ℕ} (h1 : T.i₀ ≤ i)
    (h2 : i < i₂) (y : Site l) :
    pair_tc E 𝔪 𝔟 ρ m g k (oneCell ℰ) r T w i y ω =
      pair_coef E 𝔪 𝔟 ρ m g ℰ k ω r T.i₀ T.Z w i y := by
  have h3 := h.start
  have h4 := h.stop
  have h𝔪 : 0 < 𝔪 := by linarith [h.h𝔪]
  have hst := h.pair_nodes.1
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ h.sym j ω
  have hd : stageData E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω T.i₀ =
      stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r T.i₀ := by
    rw [stageData_eq_E, hcE, stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k h.mono ω r T.i₀ h3 (by omega)]
  have h5 := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2 l
    (Ωs := Ωs) E 𝔪 𝔟 ρ V m g ℰ k ω r i h.sym h.mono h𝔪 h.hY h.h𝔟 (by omega) (by omega)
    h.V_Y h.Y_V h.l_V (h.β_V i h2) h.m_V h.ρ_pos h.ρ_le (h.some i (by omega) h2)
    (h.good i (by omega) h2)
  have hB : stepTestBound_B E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) r
      (fixed_X 0) i y ω = pair_dG E 𝔪 𝔟 ρ m g ℰ k ω r i y := by
    have hc : k r ≤ i ∧ i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r := by omega
    ext a b
    simp only [stepTestBound_B, hc, and_self, ↓reduceIte, of_apply, pair_dG]
    rw [stageObsFn_eq_E, hcE]
    exact stepTestProb_dq_eq ((h5.2.1 0 le_rfl a b).1.differentiableAt (by norm_num)) _
  unfold pair_tc pair_coef
  simp only [hd, hB]

/-- On a path of the window the martingale and the bracket of a test are `pair_mart` and
`pair_brk`. -/
theorem Pair_Run.pair_test_eq (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ T.i₀ i₂)
    (w : (Fin T.q → Pair_Label l T.N) × (Fin T.q → Pair_Label l T.N)) :
    pair_tm E 𝔪 𝔟 ρ m g k (oneCell ℰ) r T i₂ w ω =
        pair_mart E 𝔪 𝔟 ρ m g ℰ k ω r T.i₀ i₂ T.Z w ∧
      pair_tb E 𝔪 𝔟 ρ m g k (oneCell ℰ) r T i₂ w ω =
        pair_brk E 𝔪 𝔟 ρ m g ℰ k ω r T.i₀ i₂ T.Z w := by
  constructor <;> refine Finset.sum_congr rfl fun i hi => ?_
  all_goals
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    simp only [h.pair_tc_eq w h1 h2]

open Classical in
/-- A test that holds bounds the prior weight of the lists with a large martingale and a small
bracket, for every bound of the bracket below that of the test. -/
theorem Pair_Run.pair_test_lt (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ T.i₀ i₂)
    (hT : pair_tOK E 𝔪 𝔟 ρ m g k (oneCell ℰ) r T ω) {B : ℝ} (hB : B ≤ T.B) :
    ∑ w ∈ Finset.univ.filter (fun w => T.v ≤ ‖pair_mart E 𝔪 𝔟 ρ m g ℰ k ω r T.i₀ i₂ T.Z w‖ ∧
      pair_brk E 𝔪 𝔟 ρ m g ℰ k ω r T.i₀ i₂ T.Z w ≤ B), pair_prior2 T.N T.q T.I T.J w < T.κ := by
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
theorem Pair_Run.pair_later {i₀ i₁ : ℕ} (h : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₀ i₂)
    (h1 : i₀ ≤ i₁) (h2 : i₁ < i₂) : Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ tolχ i₁ i₂ :=
  { h with
    start := h.start.trans h1
    lt := h2
    stp := fun i hi hi' => h.stp i (h1.trans hi) hi' }

end Path

/-! ### The starts of the windows and the mesh points -/

section Starts

variable {n : ℕ} (g : GridNodes n) (k : ℕ → ℕ) (r : ℕ)

open Classical in
/-- The first node of the stage `r` at least `x` after the start of the stage, and the end of the
stage when there is none. -/
def pair_node (x : ℝ) : ℕ :=
  if h : ∃ i, k r ≤ i ∧ gridTime g (k r) + x ≤ gridTime g i ∧ i ≤ k (r + 1) then Nat.find h
  else k (r + 1)

variable {g k r}

/-- The start of a window is a node of the stage. -/
theorem pair_node_mem (hk : StrictMono k) (x : ℝ) :
    k r ≤ pair_node g k r x ∧ pair_node g k r x ≤ k (r + 1) := by
  classical
  unfold pair_node
  split_ifs with h
  · exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.2⟩
  · exact ⟨hk.monotone (Nat.le_succ r), le_rfl⟩

/-- The first node after `x` is before every node after `x`; it is the start of the stage, or its
time exceeds `x` by at most one grid step. -/
theorem pair_node_time {x : ℝ} (hx : 0 ≤ x) {i₂ : ℕ} (h1 : k r ≤ i₂) (h2 : i₂ ≤ k (r + 1))
    (h : gridTime g (k r) + x ≤ gridTime g i₂) :
    pair_node g k r x ≤ i₂ ∧ gridTime g (k r) + x ≤ gridTime g (pair_node g k r x) ∧
      gridTime g (pair_node g k r x) ≤ gridTime g (k r) + x + g.mesh := by
  classical
  have hex : ∃ i, k r ≤ i ∧ gridTime g (k r) + x ≤ gridTime g i ∧ i ≤ k (r + 1) := ⟨i₂, h1, h, h2⟩
  have e : pair_node g k r x = Nat.find hex := by
    unfold pair_node
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hs := Nat.find_spec hex
  rw [← e] at hs
  refine ⟨?_, hs.2.1, ?_⟩
  · rw [e]; exact Nat.find_min' hex ⟨h1, h, h2⟩
  · have hm : 0 ≤ g.mesh := by
      have := stb_stepVar_mesh g zero_le_one 0
      have h0 := (stb_stepVar g zero_le_one 0).1
      linarith
    rcases hs.1.eq_or_lt with h3 | h3
    · rw [← h3]; linarith
    · obtain ⟨j, hj⟩ : ∃ j, pair_node g k r x = j + 1 := ⟨pair_node g k r x - 1, by omega⟩
      have h4 : ¬ (k r ≤ j ∧ gridTime g (k r) + x ≤ gridTime g j ∧ j ≤ k (r + 1)) :=
        Nat.find_min hex (by rw [← e, hj]; exact Nat.lt_succ_self j)
      have h5 : gridTime g j < gridTime g (k r) + x := by
        by_contra hcon
        exact h4 ⟨by omega, not_lt.1 hcon, by omega⟩
      have h6 := stb_step_le_mesh g j
      rw [hj]; linarith

/-- §14.9, the windows of length between `step/2` and `2step`: every node of a stage is the end of
a window that starts at one of the times `s₁ + p·step`, and the window is long unless it starts with
the stage. -/
theorem pair_window_start {step : ℝ} (hh : 0 < step) (hm : g.mesh ≤ step / 2) {i₂ P : ℕ}
    (h1 : k r ≤ i₂) (h2 : i₂ ≤ k (r + 1))
    (hP : gridTime g (k (r + 1)) - gridTime g (k r) ≤ P * step) :
    ∃ p : Fin (P + 1), pair_node g k r (p * step) ≤ i₂ ∧
      gridTime g i₂ - gridTime g (pair_node g k r (p * step)) ≤ 2 * step ∧
      (pair_node g k r (p * step) = k r ∨
        step / 2 ≤ gridTime g i₂ - gridTime g (pair_node g k r (p * step))) := by
  set x := gridTime g i₂ - gridTime g (k r) with hx
  have hx0 : 0 ≤ x := sub_nonneg.2 (stb_time_mono g h1)
  have hxP : x ≤ P * step := by
    have := stb_time_mono g h2
    linarith
  by_cases hc : x < 2 * step
  · refine ⟨0, ?_⟩
    have e : ((0 : Fin (P + 1)) : ℕ) * step = 0 := by simp
    rw [e]
    obtain ⟨h3, h4, -⟩ := pair_node_time (g := g) (k := k) (r := r) le_rfl h1 h2 (by linarith)
    have h5 := pair_node_time (g := g) (k := k) (r := r) (i₂ := k r) le_rfl le_rfl
      (h1.trans h2) (by linarith)
    have h6 : k r ≤ pair_node g k r 0 := by
      classical
      unfold pair_node
      split_ifs with h
      · exact (Nat.find_spec h).1
      · exact h1.trans h2
    exact ⟨h3, by linarith, Or.inl (le_antisymm h5.1 h6)⟩
  · have hc := not_lt.1 hc
    have h3 := Nat.floor_le (div_nonneg hx0 hh.le)
    have h4 := Nat.lt_floor_add_one (x / step)
    set q := ⌊x / step⌋₊ with hq
    rw [le_div_iff₀ hh] at h3
    rw [div_lt_iff₀ hh] at h4
    have hq2 : 2 ≤ q := Nat.le_floor (by rw [Nat.cast_ofNat, le_div_iff₀ hh]; exact hc)
    have hqP : q ≤ P := by
      have : (q : ℝ) * step ≤ P * step := h3.trans hxP
      exact_mod_cast le_of_mul_le_mul_right this hh
    refine ⟨⟨q - 1, by omega⟩, ?_⟩
    have e : ((q - 1 : ℕ) : ℝ) = q - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
    simp only [e]
    obtain ⟨h5, h6, h7⟩ := pair_node_time (g := g) (k := k) (r := r) (x := (q - 1 : ℝ) * step)
      (mul_nonneg (by have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
                      linarith) hh.le) h1 h2 (by nlinarith)
    exact ⟨h5, by nlinarith, Or.inr (by nlinarith)⟩

/-- The mesh points `s₁ + e/F`: every time of the stage has one after it at distance at most
`1/F`. -/
theorem pair_mesh_point {F s₁ s L : ℝ} {Nf : ℕ} (hF : 0 < F) (h1 : s₁ ≤ s) (h2 : s ≤ s₁ + L)
    (hN : L * F ≤ Nf) : ∃ e : Fin (Nf + 1), s ≤ s₁ + e / F ∧ s₁ + e / F ≤ s + 1 / F := by
  have h3 := Nat.le_ceil ((s - s₁) * F)
  have h4 := Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.2 h1) hF.le)
  refine ⟨⟨⌈(s - s₁) * F⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.2 (le_trans ?_ hN))⟩, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hF.le
  · have : s - s₁ ≤ (⌈(s - s₁) * F⌉₊ : ℝ) / F := by rwa [le_div_iff₀ hF]
    simp only
    linarith
  · have : (⌈(s - s₁) * F⌉₊ : ℝ) / F ≤ s - s₁ + 1 / F := by
      rw [div_le_iff₀ hF, add_mul, one_div_mul_cancel hF.ne']; exact h4.le
    simp only
    linarith

end Starts

/-! ### The family of tests -/

/-- The numbers of one weight `W = (δ₁r)^k e^{(δ₁ζr)^b}` of §14.9: the weight, the start of the
ramp, the floor `B'₀`, the exponent `μ` of the sample size, and the constants `C₁`, `C_g` of the
brackets on pairs and globally. -/
structure Pair_Wt where
  /-- The scale `δ₁`. -/
  δ : ℝ
  /-- The start `ζ₋` of the ramp. -/
  ζm : ℝ
  /-- The exponent `b`. -/
  b : ℝ
  /-- The power `k`. -/
  k : ℕ
  /-- The floor `B'₀`. -/
  B : ℝ
  /-- The exponent of the sample size. -/
  μ : ℝ
  /-- The constant of the bracket on pairs. -/
  C₁ : ℝ
  /-- The constant of the global bracket. -/
  Cg : ℝ

/-- The conditions of the failure bound: `k` is large after `C₁`, and the floor is large after
`C_g`. -/
structure Pair_Wt.OK (W : Pair_Wt) : Prop where
  /-- `C₁ > 0`. -/
  C₁_pos : 0 < W.C₁
  /-- `C_g > 0`. -/
  Cg_pos : 0 < W.Cg
  /-- `k ≥ 1`. -/
  k_pos : 1 ≤ W.k
  /-- `k` exceeds the constant of the pair bracket. -/
  k_ge : 819200 * W.C₁ * 14 ≤ W.k
  /-- `B'₀ ≥ 1`. -/
  B_ge : 1 ≤ W.B
  /-- `μ ≥ 4`. -/
  μ_ge : 4 ≤ W.μ
  /-- `μ ≤ 4.4`. -/
  μ_le : W.μ ≤ 4.4
  /-- The exponent of the global tests above the floor. -/
  exp : ∀ (A K T : ℝ) (q : ℕ), W.B ≤ A → 0 < K → 0 < T → T ≤ 20 → q ≤ K / A ^ W.μ →
    14 * q * (1 + Real.log A) ≤
      (A ^ 2 / 3200000) ^ 2 / (2 * (4 * (W.Cg * A ^ 8 / K * T)))

section Family

variable {l : ℕ} [NeZero l] {n : ℕ}

/-- The scale `K = 𝔪/Y`. -/
def pair_K (𝔪 : ℝ) (m : ℂ) : ℝ := 1 / (1 / 𝔪 * m.im)

/-- A state with the scale and the width of the process at the time `s`; it fixes the distances. -/
def pair_ref (l : ℕ) [NeZero l] (𝔪 : ℝ) (m : ℂ) (s : ℝ) : RespData l :=
  ⟨pair_K 𝔪 m, m.im ^ 2 * remVar (1 / 𝔪) s, 0, 0⟩

/-- The factor of a test depends on the state only through its scale and width. -/
theorem pair_test_ref (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {Ωs : Fin (n + 1) → Type}
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (r i₀ : ℕ) (δ b ζm s₁ : ℝ) (p : ℕ) (u f : ℝ)
    (I J : Finset (Site l)) :
    pair_test (pair_ref l 𝔪 m (gridTime g i₀)) δ b ζm s₁ p u f I J =
      pair_test (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀) δ b ζm s₁ p u f I J := by
  have h := pair_rhoPair_scale (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i₀)
    (pair_ref l 𝔪 m (gridTime g i₀)) (q := 1) zero_le_one (by rw [one_mul]; rfl) I J
  rw [pair_test, pair_test, h, one_mul]

variable (𝔪 : ℝ) (m : ℂ) (g : GridNodes n) (k : ℕ → ℕ)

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
    Z := pair_test (pair_ref l 𝔪 m (gridTime g i₀)) W.δ W.b W.ζm (gridTime g (k r)) W.k
      (gridTime g i₀) f I J
    v := A ^ (2.2 : ℝ) / 16
    B := 4 * (W.C₁ * (A ^ (2.2 : ℝ)) ^ 2 / q * (40 / W.k))
    κ := Real.exp (-(13 * q)) }

/-- The indices of the tests of a stage: a weight, the kind (global or pair), the start of the
window, the mesh point and two rectangles. -/
abbrev Pair_Ix (α : Type) (P Nf l : ℕ) [NeZero l] : Type :=
  α × Bool × Fin (P + 1) × Fin (Nf + 1) × pair_list l × pair_list l

/-- The tests of §14.9 at the stage `r`: global tests on windows that start every `10`, pair tests
on windows that start every `20/k`, with mesh points every `1/F`. -/
def pair_fam {α : Type} (W : α → Pair_Wt) (P Nf N : ℕ) (F j : ℝ) (r : ℕ) (a : Pair_Ix α P Nf l) :
    Pair_Test l :=
  match a with
  | (w, true, p, _, I, J) => pair_glob 𝔪 m g k (W w) N j r (pair_node g k r (p * 10)) I J
  | (w, false, p, e, I, J) => pair_loc 𝔪 m g k (W w) N j r (pair_node g k r (p * (20 / (W w).k)))
      (gridTime g (k r) + e / F) I J

/-- The number of tests of a stage. -/
theorem pair_ix_card {α : Type} [Fintype α] (P Nf : ℕ) :
    (Fintype.card (Pair_Ix α P Nf l) : ℝ) ≤
      Fintype.card α * (2 * ((P + 1) * ((Nf + 1) * ((l : ℝ) ^ 2 * (l + 1) ^ 2) ^ 2))) := by
  have h : ((pair_list l).card : ℝ) ≤ (l : ℝ) ^ 2 * (l + 1) ^ 2 := by exact_mod_cast pair_list_card
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  push_cast
  rw [sq ((l : ℝ) ^ 2 * (l + 1) ^ 2)]
  gcongr

variable {𝔪 m g k}

/-- The allowance on the nodes of a stage: at least the floor, and at most `16(B'₀ + 1)K^{.17}`. -/
theorem pair_Au_mem {W : Pair_Wt} (hW : W.OK) (hK : 1 ≤ pair_K 𝔪 m) (j : ℝ) {r i : ℕ}
    (hi : k r ≤ i) : W.B ≤ pair_Au 𝔪 m g k W j r (gridTime g i) ∧
      pair_Au 𝔪 m g k W j r (gridTime g i) ≤ 16 * (W.B + 1) * pair_K 𝔪 m ^ (0.17 : ℝ) := by
  have hB : 0 ≤ W.B := by linarith [hW.B_ge]
  have h := stb_time_mono g hi
  exact ⟨pair_floor_le_cap hB (by linarith), pair_cap_le hB hK h ((min_le_right _ _).trans h)⟩

/-- The rate of one test of the family: at most `4e^{−K^{.25}}` for large `K`, after the weight. -/
theorem pair_fam_rate {W : Pair_Wt} (hW : W.OK) : ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ {l : ℕ} [NeZero l] {n : ℕ} {𝔪 : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ} (N : ℕ) (j : ℝ)
      {r i₀ : ℕ} (f : ℝ) (I J : Finset (Site l)), K₀ ≤ pair_K 𝔪 m → k r ≤ i₀ →
      ∀ T ∈ ({pair_glob 𝔪 m g k W N j r i₀ I J, pair_loc 𝔪 m g k W N j r i₀ f I J} :
        Set (Pair_Test l)),
      0 ≤ T.v ∧ 0 < T.B ∧ 0 < T.κ ∧ 4 * Real.exp (-(T.v / 2) ^ 2 / (2 * T.B)) / T.κ ≤
        4 * Real.exp (-(pair_K 𝔪 m ^ (0.25 : ℝ))) := by
  have hB1 := hW.B_ge
  obtain ⟨K₀, hK₀, hs⟩ := pair_sample_size (16 * (W.B + 1)) 1 (by linarith) one_pos
  refine ⟨K₀, hK₀, ?_⟩
  intro l _ n 𝔪 m g k N j r i₀ f I J hK hi T hT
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
theorem pair_fam_ok {α : Type} [Finite α] {W : α → Pair_Wt} (hW : ∀ a, (W a).OK) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ {l : ℕ} [NeZero l] {n : ℕ} {𝔪 : ℝ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ}
      (P Nf N : ℕ) (F j : ℝ) (r : ℕ) (a : Pair_Ix α P Nf l), StrictMono k → K₀ ≤ pair_K 𝔪 m →
      let T := pair_fam 𝔪 m g k W P Nf N F j r a
      k r ≤ T.i₀ ∧ T.i₀ ≤ k (r + 1) ∧ 0 ≤ T.v ∧ 0 < T.B ∧ 0 < T.κ ∧
        4 * Real.exp (-(T.v / 2) ^ 2 / (2 * T.B)) / T.κ ≤
          4 * Real.exp (-(pair_K 𝔪 m ^ (0.25 : ℝ))) := by
  choose K hK h using fun a => pair_fam_rate (hW a)
  obtain ⟨K₀, hK₀⟩ := Finite.bddAbove_range K
  refine ⟨max 1 K₀, le_max_left _ _, ?_⟩
  intro l _ n 𝔪 m g k P Nf N F j r a hk hKm
  have hKa : ∀ w, K w ≤ pair_K 𝔪 m := fun w =>
    (hK₀ (Set.mem_range_self w)).trans ((le_max_right _ _).trans hKm)
  obtain ⟨w, gl, p, e, I, J⟩ := a
  cases gl
  · have h1 := pair_node_mem (g := g) (r := r) hk (p * (20 / (W w).k))
    exact ⟨h1.1, h1.2, h w N j (gridTime g (k r) + e / F) I.val J.val (hKa w) h1.1 _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  · have h1 := pair_node_mem (g := g) (r := r) hk (p * 10)
    exact ⟨h1.1, h1.2, h w N j 0 I.val J.val (hKa w) h1.1 _ (Set.mem_insert _ _)⟩

end Family

/-! ### No first contact with the pair line -/

/-- The exponent `μ = 4 + .2(1 + θ)`, `θ = (1 + σ_b)/2`, of the sample size for the exponent `b`. -/
def pair_mu (b : ℝ) : ℝ := 4 + 0.2 * (1 + (1 + pair_sig b) / 2)

/-- The numerical conditions of §14.9 on one scale: `K` is large, `log M` and the number `N` of bins
are at most `C(1 + log K)`, the bins cover the masses, the grid errors are small against the largest
weight that is tested, and the mesh `1/F` of the points `f` is fine. -/
structure Pair_Num (a CM C K₀ K M V ϖ F : ℝ) (k N : ℕ) : Prop where
  /-- `K ≥ K₀`. -/
  K_ge : K₀ ≤ K
  /-- `1 + log M ≤ C(1 + log K)`. -/
  logM : 1 + Real.log M ≤ C * (1 + Real.log K)
  /-- `1 + N ≤ C(1 + log K)`. -/
  bins : (1 + N : ℝ) ≤ C * (1 + Real.log K)
  /-- `K ≤ 2^N`. -/
  pow : K ≤ 2 ^ N
  /-- The bins cover the masses. -/
  mass : (2 : ℝ) ^ (-(4 / 3 * N : ℝ)) ≤ M ^ (-a)
  /-- `ϖ ≥ 0`. -/
  err_nonneg : 0 ≤ ϖ
  /-- The grid errors are small. -/
  err : pair_far M a CM * (2 * V ^ 2 * (ϖ + ϖ * 20) * pair_vb N) ≤ 1 / 1600000
  /-- The mesh is fine. -/
  mesh : 101 * (k + pair_far M a CM) ≤ 2 * F

section Exclusion

/-- §14.9, **no first contact inside a stage**. Let the tests of the stage `r` hold for a family
that contains the weight `W`, and let the run be good before the node `i₂` of the stage. If the pair
line (14.18) [wa:pair] for the weight `(δ₁r)^k e^{(δ₁ζr)^b}` with the allowance `A₀` holds at the
nodes of the stage before `i₂`, with ratios `1/128` at the start of the stage, then it holds at
`i₂`. The states up to `i₂` are only assumed with the allowance `κA₀`. The constant `C₁` depends on
the gap constant, the low moment `C_L` and `κ`; the power `k` is chosen after it, then `δ₁` and
`C_M`, then the floor. -/
theorem pair_stage_line (C₀ CL κ : ℝ) (hC₀ : 1 ≤ C₀) (hκ : 1 ≤ κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (p : ℕ) (a δ CM b : ℝ), 200 ≤ p → 819200 * C₁ * 14 ≤ p → 0 < a →
    Pair_Par δ 1 b p → 0 ≤ CM → ∃ Cg Bf : ℝ, 1 ≤ Bf ∧ ∀ B : ℝ, Bf ≤ B →
    (∀ ζm : ℝ, (⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ : Pair_Wt).OK) ∧
    ∀ C : ℝ, 1 ≤ C → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ (l : ℕ) [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
      (E 𝔪 𝔟 ρ V ϖ : ℝ) (m : ℂ) (g : GridNodes n)
      (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
      (ω : GridSpace (Site l) n Ωs) (r i₂ : ℕ) (M ζm F j : ℝ) (α : Type) (Ws : α → Pair_Wt) (w : α)
      (P Nf N : ℕ),
      let d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r
      let s₁ := gridTime g (k r)
      let ζ := fun i => zetaRamp ζm s₁ (gridTime g i)
      let A := fun i => pairCap B (pair_K 𝔪 m) s₁ j (gridTime g i)
      Ws w = ⟨δ, ζm, b, p, B, pair_mu b, C₁, Cg⟩ → 0 ≤ ζm →
      Pair_Num a CM C K₀ (pair_K 𝔪 m) M V ϖ F p N →
      g.mesh ≤ 10 / p → gridTime g (k (r + 1)) - s₁ ≤ P * (20 / p) →
      (gridTime g (k (r + 1)) - s₁) * F ≤ Nf → j ≤ s₁ →
      Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ ϖ (k r) i₂ →
      (∀ x, pair_tOK E 𝔪 𝔟 ρ m g k (oneCell ℰ) r (pair_fam 𝔪 m g k Ws P Nf N F j r x) ω) →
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
  intro l _ n Ωs _ E 𝔪 𝔟 ρ V ϖ m g ℰ k ω r i₂ M ζm F j α Ws w P Nf N d s₁ ζ A hw hζm hNum hmesh hP
    hNf hj hrun hT hS hL hs1 hs2 hline
  -- the scale
  set K := pair_K 𝔪 m with hKd
  have hKK := hNum.K_ge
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
      Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r V ϖ ϖ i₀ i₂ ∧
      Pair_Window (pair_ds E 𝔪 𝔟 ρ m g ℰ k ω r i₀) (i₂ - i₀) C₀ a M δ b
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
    obtain ⟨-, I, hI, J, hJ, hbig⟩ := hglob l E 𝔪 𝔟 ρ V ϖ ϖ m g ℰ k ω r i₀ i₂ M b CL (pair_mu b)
      (fun q => ζ (i₀ + q)) (κ * A i₀) Au (A i₂) ra N hr hW hLo (by linarith) hμ.le hμ'.le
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
    obtain ⟨-, hbig⟩ := hpair l E 𝔪 𝔟 ρ V ϖ ϖ m g ℰ k ω r i₀ i₂ M ζm s₁ (κ * A i₀) Au (A i₂) ra f p
      N I J hr hW hLo he1 (by linarith) hζm hp hkf hmesh' (hAu ▸ hBB1.trans (hA1 i₀))
      (by linarith [hA1 i₂]) (by rw [hAu]) (hAu ▸ (hA3 i₀ i₂ hx2.le).2) hra0 hra
      ((le_max_left _ _).trans hKK) (hAu ▸ hA2 i₀ hx1) hlM hbins hNum.pow hN
      (herr.trans (by norm_num)) (hAu ▸ hinit)
      ⟨x₀, a₁, b₁, g1, g2, rfl⟩ ⟨y₀, a₂, b₂, g3, g4, rfl⟩ hcon
    have ht := hT (w, false, x, e, ⟨I, pair_rect_mem_list _ _ _⟩, ⟨J, pair_rect_mem_list _ _ _⟩)
    simp only [pair_fam, hw] at ht
    have h8 := Pair_Run.pair_test_lt (T := pair_loc 𝔪 m g k W N j r i₀ f I J) hr ht
      (B := 4 * (C₁ * (Au ^ (2.2 : ℝ)) ^ 2 / ⌊K / Au ^ pair_mu b⌋₊ *
        (gridTime g i₂ - gridTime g i₀))) (by
        simp only [pair_loc]
        have h9 : 0 < Au := by linarith [hA1 i₀]
        gcongr
        rw [le_div_iff₀ hp0]; linarith)
    simp only [pair_loc, pair_test_ref E 𝔪 𝔟 ρ m g ℰ k ω r i₀] at h8
    exact absurd (hbig.trans_lt h8) (lt_irrefl _)

end Exclusion

/-! ### The scales -/

section Scales

/-- The number of bins `N = ⌈2e log 𝔪⌉` for polynomial sizes in `M = 𝔪^e`. -/
def pair_N (e 𝔪 : ℝ) : ℕ := ⌈2 * e * Real.log 𝔪⌉₊

/-- `K = 𝔪/Y ≥ 𝔪^{1/2}` for large `𝔪`. -/
theorem pair_K_large (C₀ : ℝ) (hC₀ : 0 < C₀) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ m : ℂ, 0 < m.im →
    m.im ≤ C₀ * (2 + Real.log 𝔪) → 𝔪 ^ (1 / 2 : ℝ) ≤ pair_K 𝔪 m := by
  obtain ⟨M, hM1, hM⟩ := stb_log_large (K0 := C₀ * 2) (K1 := C₀) (K2 := 1) (e := 1 / 2)
    (by positivity) hC₀.le one_pos (by norm_num)
  filter_upwards [eventually_ge_atTop M] with 𝔪 h1 m hY hYhi
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h2 := hM 𝔪 h1
  have e1 : pair_K 𝔪 m = 𝔪 / m.im := by unfold pair_K; field_simp
  rw [e1, le_div_iff₀ hY]
  have h3 : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := by rw [div_one] at h2; linarith
  calc _ ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) := by gcongr
    _ = 𝔪 := by rw [← Real.rpow_add h𝔪0]; norm_num

/-- The numerical conditions of §14.9 hold for large `𝔪` with `M = 𝔪^e`, `V = l²`,
`N = ⌈2e log 𝔪⌉`, the grid errors `ϖ = l^{−2(26e+4)}` and the mesh `𝔪^{−(14e+1)}`. -/
theorem pair_num_large (c₀ C₀ e CM K₀ : ℝ) (p : ℕ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (he : 1 ≤ e)
    (hCM : 0 ≤ CM) : ∀ᶠ 𝔪 : ℝ in atTop, ∀ (l : ℕ), 𝔪 ^ 32 ≤ (l : ℝ) → ∀ m : ℂ, c₀ ≤ m.im →
      m.im ≤ C₀ * (2 + Real.log 𝔪) →
      Pair_Num 1 CM (2 + 4 * e) K₀ (pair_K 𝔪 m) (𝔪 ^ e) ((l : ℝ) ^ 2)
        (((l : ℝ) ^ 2) ^ (-(26 * e + 4))) (𝔪 ^ (14 * e + 1)) p (pair_N e 𝔪) := by
  set D : ℝ := (1 + CM) ^ 2 * 2 * 21 * (64 * 256) with hD
  have hD0 : 0 < D := by positivity
  filter_upwards [pair_K_large C₀ hC₀, eventually_ge_atTop (max 1 K₀ ^ 2), eventually_ge_atTop 2,
    eventually_ge_atTop (1600000 * D), eventually_ge_atTop (101 * (p + (1 + CM) ^ 2)),
    (tendsto_rpow_atTop (show (0 : ℝ) < 0.3 by norm_num)).eventually_ge_atTop (1 / c₀)]
    with 𝔪 hK h1 h2 h3 h4 h5 l hl m hYlo hYhi
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hK := hK m hY hYhi
  set K := pair_K 𝔪 m with hKd
  have hΛ : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have hKh : 0 < 𝔪 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos h𝔪0 _
  have hlogK : Real.log 𝔪 ≤ 2 * Real.log K := by
    have := Real.log_le_log hKh hK
    rw [Real.log_rpow h𝔪0] at this
    linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set N := pair_N e 𝔪 with hN
  have hx0 : 0 ≤ 2 * e * Real.log 𝔪 := by positivity
  have hN1 : 2 * e * Real.log 𝔪 ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * e * Real.log 𝔪 + 1 := (Nat.ceil_lt_add_one hx0).le
  have he0 : 0 < e := by linarith
  have h2N : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  have hfar : pair_far (𝔪 ^ e) 1 CM = (1 + CM) ^ 2 * 𝔪 ^ (14 * e) := by
    unfold pair_far
    rw [Real.rpow_one, ← Real.rpow_natCast (𝔪 ^ e), ← Real.rpow_mul h𝔪0.le]
    congr 2; push_cast; ring
  have hL𝔪 : 𝔪 ≤ (l : ℝ) ^ 2 := by
    have h6 : 𝔪 ≤ 𝔪 ^ 32 := le_self_pow₀ h𝔪1 (by norm_num)
    have h7 : 𝔪 ≤ (l : ℝ) := h6.trans hl
    nlinarith
  set L : ℝ := (l : ℝ) ^ 2 with hL
  have hL0 : 0 < L := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, (Real.rpow_pos_of_pos hL0 _).le, ?_, ?_⟩
  · refine le_trans ?_ hK
    have h6 : max 1 K₀ = (max 1 K₀ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (le_trans zero_le_one (le_max_left _ _))]
    exact (le_max_right 1 K₀).trans
      (h6.le.trans (Real.rpow_le_rpow (by positivity) h1 (by norm_num)))
  · rw [Real.log_rpow h𝔪0]; nlinarith
  · nlinarith
  · rw [h2N]
    have e1 : K = 𝔪 / m.im := by rw [hKd]; unfold pair_K; field_simp
    calc K ≤ 𝔪 * (1 / c₀) := by
          rw [e1, div_eq_mul_one_div]
          gcongr
      _ ≤ 𝔪 * 𝔪 ^ (0.3 : ℝ) := by gcongr
      _ = Real.exp (1.3 * Real.log 𝔪) := by
          rw [mul_comm (1.3 : ℝ), ← Real.rpow_def_of_pos h𝔪0,
            show (1.3 : ℝ) = 1 + 0.3 by norm_num, Real.rpow_add h𝔪0, Real.rpow_one]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · rw [Real.rpow_def_of_pos (by norm_num), ← Real.rpow_mul h𝔪0.le, Real.rpow_def_of_pos h𝔪0,
      Real.exp_le_exp]
    nlinarith
  · have h6 : pair_vb N ≤ 64 * 256 * 𝔪 ^ (12 * e) := by
      have h7 : (1 + N : ℝ) ≤ 2 ^ N := by
        have := Nat.lt_two_pow_self (n := N)
        have h8 : 1 + N ≤ 2 ^ N := by omega
        exact_mod_cast h8
      have h9 : ((2 : ℝ) ^ N) ^ 8 ≤ 256 * 𝔪 ^ (12 * e) := by
        have e3 : (256 : ℝ) = Real.exp (8 * Real.log 2) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
        rw [h2N, ← Real.exp_natCast_mul, Real.rpow_def_of_pos h𝔪0, e3, ← Real.exp_add,
          Real.exp_le_exp]
        push_cast
        have h10 : (N : ℝ) * Real.log 2 ≤ (2 * e * Real.log 𝔪 + 1) * Real.log 2 := by gcongr
        have h11 : e * Real.log 𝔪 * Real.log 2 ≤ e * Real.log 𝔪 * 0.75 := by
          gcongr; linarith
        nlinarith
      unfold pair_vb
      calc (8 * (1 + N : ℝ) ^ 2 * 4 ^ N) ^ 2 ≤ (8 * (2 ^ N) ^ 2 * 4 ^ N) ^ 2 := by gcongr
        _ = 64 * ((2 : ℝ) ^ N) ^ 8 := by
            rw [show (4 : ℝ) ^ N = (2 ^ N) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
            ring
        _ ≤ _ := by rw [mul_assoc]; gcongr
    rw [hfar]
    have h12 : 0 < L ^ (-(26 * e + 4)) := Real.rpow_pos_of_pos hL0 _
    have h13 : L ^ 2 * L ^ (-(26 * e + 4)) ≤ 𝔪 ^ (-(26 * e + 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos h𝔪0 hL𝔪 (by linarith))
      congr 1; push_cast; ring
    have h14 : 𝔪 ^ (14 * e) * 𝔪 ^ (12 * e) * 𝔪 ^ (-(26 * e + 2)) = (𝔪 ^ 2)⁻¹ := by
      rw [← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0, ← Real.rpow_natCast, ← Real.rpow_neg h𝔪0.le]
      congr 1; push_cast; ring
    calc _ ≤ (1 + CM) ^ 2 * 𝔪 ^ (14 * e) * (2 * L ^ 2 *
          (L ^ (-(26 * e + 4)) + L ^ (-(26 * e + 4)) * 20) * (64 * 256 * 𝔪 ^ (12 * e))) := by
          gcongr
      _ = D * (𝔪 ^ (14 * e) * 𝔪 ^ (12 * e)) * (L ^ 2 * L ^ (-(26 * e + 4))) := by rw [hD]; ring
      _ ≤ D * (𝔪 ^ (14 * e) * 𝔪 ^ (12 * e)) * 𝔪 ^ (-(26 * e + 2)) := by gcongr
      _ = D * (𝔪 ^ 2)⁻¹ := by rw [mul_assoc, h14]
      _ ≤ 1 / 1600000 := by
          rw [mul_inv_le_iff₀ (by positivity)]
          have h15 : 𝔪 ≤ 𝔪 ^ 2 := le_self_pow₀ h𝔪1 (by norm_num)
          linarith
  · rw [hfar, Real.rpow_add h𝔪0, Real.rpow_one]
    have h6 : 1 ≤ 𝔪 ^ (14 * e) := Real.one_le_rpow h𝔪1 (by positivity)
    calc 101 * (p + (1 + CM) ^ 2 * 𝔪 ^ (14 * e)) ≤
          101 * (p * 𝔪 ^ (14 * e) + (1 + CM) ^ 2 * 𝔪 ^ (14 * e)) := by
            gcongr
            exact le_mul_of_one_le_right (Nat.cast_nonneg p) h6
      _ = 𝔪 ^ (14 * e) * (101 * (p + (1 + CM) ^ 2)) := by ring
      _ ≤ 𝔪 ^ (14 * e) * 𝔪 := by gcongr
      _ ≤ _ := by have : 0 ≤ 𝔪 ^ (14 * e) * 𝔪 := by positivity
                  linarith

variable {l : ℕ} [NeZero l] {n : ℕ}

/-- On a good draw every step of the grid lies in the step ball, and its remainder is at most
`l^{−2A}` per unit time on a mesh that is fine after `A`. -/
theorem pair_stp {aρ 𝔪 At : ℝ} (h𝔪 : 1 ≤ 𝔪) (haρ : 19 ≤ aρ) (hAt : 0 ≤ At)
    (hl0 : 4000 ≤ (l : ℝ) ^ 2) (hl : 2 * fixed_C₁ < (l : ℝ) ^ 2) {g : GridNodes n}
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(4 * (fixed_A₁ + At + aρ + 40))))
    {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hi : i < n) :
    fixed_Stp 𝔪 (((l : ℝ) ^ 2) ^ (-aρ)) ((l : ℝ) ^ 2) (((l : ℝ) ^ 2) ^ (-At)) g ω i := by
  have hC1 : 1 ≤ fixed_C₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have hL1 : 1 ≤ (l : ℝ) ^ 2 := by linarith
  have hL0 : 0 < (l : ℝ) ^ 2 := by linarith
  have h1 := rowNode_steps g ω (𝔪 := 𝔪) (L := (l : ℝ) ^ 2) (K := 1) (C₁ := fixed_C₁)
    (A₁ := fixed_A₁ + At) (aρ := aρ) h𝔪 hL1 one_pos (by linarith) (by linarith) haρ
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
  · set X := ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ^ 3 +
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
    {E 𝔪 𝔟 ρ L₀ Θ ϖ ϖ₀ tol₀ Cp CP vlo vhi : ℝ} {R Ns : ℕ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ} {k : ℕ → ℕ}
    {ω : GridSpace (Site l) n Ωs} {r i₂ : ℕ}
    (h : fixed_Env 𝔪 𝔟 ρ m g k Ns l L₀ Θ ((l : ℝ) ^ 2) ϖ₀ tol₀ Cp CP vlo vhi R) (hY : 0 < m.im)
    (hr : r < Ns) (h1 : k r < i₂) (h2 : i₂ ≤ k (r + 1)) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hsome : ∀ i, k r ≤ i → i < i₂ → (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω r i).isSome)
    (hgood : ∀ i, k r ≤ i → i < i₂ → fixed_Good m (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω r i))
    (hstp : ∀ i < n, fixed_Stp 𝔪 ρ ((l : ℝ) ^ 2) ϖ g ω i)
    (ht : StageTestOK E 𝔪 𝔟 ρ m g (oneCell ℰ) k (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ)) []
      [fixed_X 0] 1 ϖ ω r) :
    Pair_Run E 𝔪 𝔟 ρ m g ℰ k ω r ((l : ℝ) ^ 2) ϖ ϖ (k r) i₂ := by
  have h3 : i₂ ≤ k Ns := h2.trans (h.hk.monotone hr)
  exact
    { sym := hs
      mono := h.hk
      h𝔪 := h.h𝔪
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

end Scales

/-! ### The probability of the tests -/

section Prob

/-- The second-order sums of the resolvent: their rate on a fine mesh. -/
private theorem pairTestsProb_chaos {L C A At 𝔪 DS μ : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔪L : 𝔪 ≤ L) (hC0 : 0 < C)
    (hC : 1536 * C ^ 2 ≤ 𝔪) (hDS : 0 ≤ DS) (hμ : μ ≤ L ^ (-(2 * A + 2 * At + 5 + DS))) :
    L ^ 2 * (8 * (1 / 𝔪 * μ * (1 / 𝔪) * L ^ 2 * (C * L ^ A) ^ 2) / (L ^ (-At)) ^ 2) ≤
      𝔪 ^ (-DS) / 192 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hL1 : 1 ≤ L := h𝔪.trans h𝔪L
  have hL0 : 0 < L := by linarith
  have hp : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hq : 0 < L ^ (-At) := Real.rpow_pos_of_pos hL0 _
  have hpD : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
  have hp5 : 0 < L ^ (-(2 * A + 2 * At + 5 + DS)) := Real.rpow_pos_of_pos hL0 _
  have h1 : 1 / 𝔪 * μ * (1 / 𝔪) ≤ L ^ (-(2 * A + 2 * At + 5 + DS)) := by
    have h2 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪
    have h3 : 0 < 1 / 𝔪 := by positivity
    calc _ ≤ 1 / 𝔪 * L ^ (-(2 * A + 2 * At + 5 + DS)) * (1 / 𝔪) := by gcongr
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

/-- §14.9: the pair tests of a finite family of weights are causal in the corrections, measurable
for the past at the end of their stage, and fail with conditional probability at most `𝔪^{−D_*}/64`.
The windows start every `10` (global) and every `20/k` (pairs), the mesh points `f` have the spacing
`𝔪^{−Q}`, and the second-order sums of the resolvent are at most `l^{−2A}`. The mesh of the grid is
fine after `A`; `𝔪` is large after the family, `Q`, `A` and the stage length. The number `N` of bins
and the first stage start `j` of the tests are free. -/
theorem pair_tests_prob (c₀ C₀ Ab B₀ DS L₀ Q At : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hDS : 0 ≤ DS) (hL₀ : 1 ≤ L₀) (hQ : 0 ≤ Q) (hAt : 0 ≤ At) {α : Type} [Finite α]
    (W : α → Pair_Wt) (hW : ∀ a, (W a).OK) (P : ℕ) :
    ∃ Ag₀ : ℝ, ∀ᶠ 𝔪 : ℝ in atTop, ∀ (𝔟 : ℝ), 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (Pr : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (Pr k)] (g : GridNodes n)
      (E aρ CJ Cc Ag j : ℝ) (Ns N : ℕ) (k : ℕ → ℕ),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) Ns k → 19 ≤ aρ →
      StepTestsE (l := l) 𝔪 DS Pr k Ns
        (CorrHyp E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k Ns CJ Cc)
        (pair_T E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g k
          (pair_fam 𝔪 m g k W P ⌈2 * L₀ * 𝔪 ^ Q⌉₊ N (𝔪 ^ Q) j) (((l : ℝ) ^ 2) ^ (-At))) := by
  have := Fintype.ofFinite α
  have hC1 : 1 ≤ fixed_C₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.1
  have hA1 : 18 ≤ fixed_A₁ := fixed_runStep.choose_spec.choose_spec.choose_spec.2.1
  have hstep := fixed_runStep.choose_spec.choose_spec.choose_spec.2.2.2
  obtain ⟨K₀, hK₀, hfam⟩ := pair_fam_ok hW
  set Kc : ℝ := max (max (10 ^ 6 * (Real.exp (2 * L₀) * (1 * ((1 + 0) * (1 + fixed_CW)))))
    (2 * C₀)) (max (1 / c₀) (10 ^ 6)) with hKc
  have hKc1 : 10 ^ 6 * (Real.exp (2 * L₀) * (1 * ((1 + 0) * (1 + fixed_CW)))) ≤ Kc :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hKc2 : 2 * C₀ ≤ Kc := (le_max_right _ _).trans (le_max_left _ _)
  have hKc3 : 1 / c₀ ≤ Kc := (le_max_left _ _).trans (le_max_right _ _)
  have hKc4 : 10 ^ 6 ≤ Kc := (le_max_right _ _).trans (le_max_right _ _)
  set cu : ℝ := Fintype.card α * (2 * ((P + 1) * ((2 * L₀ + 2) * 16))) with hcu
  have hcu0 : 0 ≤ cu := by positivity
  refine ⟨2 * fixed_A₁ + 2 * At + 5 + DS, ?_⟩
  filter_upwards [fixed_size Ab Kc hAb (le_trans (by norm_num) hKc4), pair_K_large C₀ hC₀,
    eventually_ge_atTop (K₀ ^ 2), eventually_ge_atTop (1536 * fixed_C₁ ^ 2),
    eventually_ge_atTop (24 * (Nat.factorial 12 * 2 ^ 12 : ℝ)), eventually_ge_atTop (16 : ℝ),
    pairTestsProb_union (Q + 8 * (B₀ + 1)) cu DS hcu0]
    with 𝔪 hsize hKl hK₀𝔪 hC₁𝔪 hC12 h16 hun
  intro 𝔟 h𝔟0 h𝔟2 h𝔪𝔟 l _ hl32 hlB m hYlo hYhi hre n Ωs _ Pr _ g E aρ CJ Cc Ag j Ns N k hAg hmesh
    hdiv haρ
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY : 0 < m.im := hc₀.trans_le hYlo
  have hγ : 0 < 1 / 𝔪 := by positivity
  have h := fixed_env (Cp := 1) (CP := 0) hc₀ hC₀ hL₀ haρ le_rfl le_rfl
    (hsize 𝔟 h𝔟0 h𝔟2 h𝔪𝔟) hKc1 hKc2 hKc3 hKc4 hl32 hYlo hYhi hre hdiv
  have hk := h.hk
  have hL64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hl32 2
    rwa [← pow_mul] at this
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
    hfam (g := g) (k := k) P Nf N (𝔪 ^ Q) j r a hk hK₀K
  refine ⟨pair_causal E 𝔪 𝔟 _ m g k hk _ (fun r a => (hTs r a).1) _, fun ℰ hℰ => ?_⟩
  have hs := hℰ.1.1
  have hme := hℰ.1.2
  have hcE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  have hloc : ∀ r < Ns, ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
      k r ≤ i → i < k r + stageStop (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i Z a b)
        (gridX g (1 / 𝔪) i ω) ∧
      ∀ y y' : Site l, ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω r (fixed_X 0) i)
        (gridX g (1 / 𝔪) i ω) a b y y'‖ ≤ fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁ := by
    intro r hr ω i h1 h2 a b
    have hkk := hk (Nat.lt_add_one r)
    have hτ := stepTestProb_stop_le (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r
    have h2' : i < k (r + 1) := by omega
    have hOK := stepTestProb_stop_ok (fixed_OK E 𝔪 𝔟 ρ m g k (oneCell ℰ) ω) k r (r := i - k r)
      (by omega)
    rw [show k r + (i - k r) = i by omega] at hOK
    obtain ⟨hsome, hgood⟩ := hOK
    rw [stageRoot_eq_E, hcE, ← stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω r i h1 h2'] at hsome
    rw [stageData_eq_E, hcE, ← stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω r i h1 h2'] at hgood
    have h3 := hstep l E 𝔪 𝔟 ρ ((l : ℝ) ^ 2) m g ℰ k ω r i hs hk h𝔪0 hY h.h𝔟 h1 h2' h.hVY h.hYV
      h.hlV (h.hβV i (h2'.le.trans (hk.monotone hr))) h.hVm h.hρ h.hρW hsome hgood
    have h4 := h3.2.1 0 le_rfl a b
    rw [stageObsFn_eq_E, hcE]
    exact ⟨h4.1, h4.2.1⟩
  refine ⟨fun r hr => pair_T_meas hk hY.ne' hme r fun ω i h1 h2 a b => (hloc r hr ω i h1 h2 a b).1,
    fun r hr => ?_⟩
  refine stb_jfb_le ?_ (pair_T_fail Pr hk hY.ne' h𝔪0 (Real.rpow_pos_of_pos hL0 _) hme r
    (K := fixed_C₁ * ((l : ℝ) ^ 2) ^ fixed_A₁) (M := 1 / 𝔪 * g.mesh)
    (fun i => stb_stepVar_mesh g hγ.le i) (by positivity)
    (fun ω i h1 h2 a b => (hloc r hr ω i h1 h2 a b).1)
    (fun ω i h1 h2 a b y y' => (hloc r hr ω i h1 h2 a b).2 y y') (hTs r))
  have hdraw : 2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k r) (min (k (r + 1)) n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 192 := by
    refine (stb_rate_draw (l := l) g h𝔪1 (DS := DS + 1)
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
    (by linarith) hC₁𝔪 hDS hmesh'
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

end Prob

end Anderson2D.Stage
