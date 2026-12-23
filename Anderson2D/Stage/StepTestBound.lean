module

public import Anderson2D.Stage.StepTestProb
public import Anderson2D.Stage.RowTestsNorm
public import Anderson2D.Stage.StepTests
public import Anderson2D.Stage.BaseAnalytic
public import Anderson2D.Stage.BaseAnalyticQ
public import Anderson2D.Stage.BaseExpand
public import Anderson2D.Stage.BaseBranch

/-!
# The failure bounds of the smoothing stage tests

The stopped primitive, chaos and draw tests of the smoothing family of a stage are causal,
measurable for the past at the end of the stage (for the stages `j < N` of the division) and
fail with probability at most `𝔪^{−D_*}/4` given any past event; the node, rate and failure
lemmas used for them serve the scalar family as well.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The grid clock -/

section Clock

variable {n : ℕ}

/-- The node times along `ℕ` increase. -/
theorem stb_time_mono (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The node times are nonnegative. -/
theorem stb_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  have h := stb_time_mono g (Nat.zero_le k)
  have e : gridTime g 0 = 0 := by
    simp only [gridTime, Nat.zero_min]
    exact g.time_zero
  linarith

/-- The step variance is the decrease of the remaining variance on every step of `ℕ`. -/
theorem stb_stepVar_eq (g : GridNodes n) (γ : ℝ) (i : ℕ) :
    g.stepVarN γ i = remVar γ (gridTime g i) - remVar γ (gridTime g (i + 1)) := by
  unfold GridNodes.stepVarN
  split_ifs with hi
  · have e1 : gridTime g i = g.time (⟨i, hi⟩ : Fin n).castSucc := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left hi.le]
    have e2 : gridTime g (i + 1) = g.time (⟨i, hi⟩ : Fin n).succ := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left (Nat.succ_le_of_lt hi)]
    rw [e1, e2]
    rfl
  · have e : gridTime g i = gridTime g (i + 1) := by
      simp only [gridTime]
      congr 2
      omega
    rw [e, sub_self]

/-- `0 ≤ v_i ≤ β_{s_i}(s_{i+1} − s_i)`. -/
theorem stb_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (i : ℕ) :
    0 ≤ g.stepVarN γ i ∧
      g.stepVarN γ i ≤ remVar γ (gridTime g i) * (gridTime g (i + 1) - gridTime g i) := by
  rw [stb_stepVar_eq]
  set a := gridTime g i
  set b := gridTime g (i + 1)
  have hab : a ≤ b := stb_time_mono g (Nat.le_succ i)
  simp only [remVar]
  have hb : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]
    ring_nf
  have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
    have := Real.add_one_le_exp (-(b - a))
    linarith
  have h2 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc : 0 ≤ γ * Real.exp (-a) := mul_nonneg hγ (Real.exp_pos _).le
  rw [hb]
  constructor
  · have := mul_nonneg hc (sub_nonneg.2 h2)
    nlinarith
  · have := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(b - a)) ≤ b - a by linarith) hc
    nlinarith

/-- The step variances of the steps of the grid are positive for `γ > 0`. -/
theorem stb_stepVar_pos (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) {i : ℕ} (hi : i < n) :
    0 < g.stepVarN γ i := by
  rw [stb_stepVar_eq]
  have hlt : gridTime g i < gridTime g (i + 1) := by
    simp only [gridTime]
    refine g.strictMono (Fin.mk_lt_mk.2 ?_)
    simp only [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
    omega
  simp only [remVar]
  have := Real.exp_lt_exp.2 (neg_lt_neg hlt)
  nlinarith

/-- A telescoping sum over `[a, b)`. -/
theorem stb_tele (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

/-- The step variances over `[a, b)` sum to at most `γ`. -/
theorem stb_sum_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (a b : ℕ) :
    ∑ i ∈ Finset.Ico a b, g.stepVarN γ i ≤ γ := by
  rcases le_or_gt a b with hab | hab
  · have e : ∑ i ∈ Finset.Ico a b, g.stepVarN γ i =
        remVar γ (gridTime g a) - remVar γ (gridTime g b) := by
      have h := stb_tele (fun i => -remVar γ (gridTime g i)) hab
      have e2 : ∑ i ∈ Finset.Ico a b, g.stepVarN γ i = ∑ i ∈ Finset.Ico a b,
          (-remVar γ (gridTime g (i + 1)) - -remVar γ (gridTime g i)) :=
        Finset.sum_congr rfl fun i _ => by rw [stb_stepVar_eq]; ring
      rw [e2, h]
      ring
    rw [e]
    have h1 : remVar γ (gridTime g a) ≤ γ := by
      unfold remVar
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g a))
      nlinarith
    have h2 : 0 ≤ remVar γ (gridTime g b) := mul_nonneg hγ (Real.exp_pos _).le
    linarith
  · rw [Finset.Ico_eq_empty_of_le hab.le, Finset.sum_empty]
    exact hγ

/-- Every step is at most the mesh. -/
theorem stb_step_le_mesh (g : GridNodes n) (i : ℕ) :
    gridTime g (i + 1) - gridTime g i ≤ g.mesh := by
  by_cases hi : i < n
  · have e1 : gridTime g i = g.time (⟨i, hi⟩ : Fin n).castSucc := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left hi.le]
    have e2 : gridTime g (i + 1) = g.time (⟨i, hi⟩ : Fin n).succ := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left (Nat.succ_le_of_lt hi)]
    rw [e1, e2]
    unfold GridNodes.mesh
    exact le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove (⟨i, hi⟩ : Fin n)
  · have e : gridTime g i = gridTime g (i + 1) := by
      simp only [gridTime]
      congr 2
      omega
    rw [e, sub_self]
    exact Real.iSup_nonneg fun k : Fin n => sub_nonneg.2 (g.strictMono Fin.castSucc_lt_succ).le

/-- `v_i ≤ γ·mesh`. -/
theorem stb_stepVar_mesh (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (i : ℕ) :
    g.stepVarN γ i ≤ γ * g.mesh := by
  obtain ⟨-, h⟩ := stb_stepVar g hγ i
  have h1 : remVar γ (gridTime g i) ≤ γ := by
    unfold remVar
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g i))
    nlinarith
  have h2 := stb_step_le_mesh g i
  have h3 : 0 ≤ gridTime g (i + 1) - gridTime g i := sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have h4 : 0 ≤ remVar γ (gridTime g i) := mul_nonneg hγ (Real.exp_pos _).le
  calc g.stepVarN γ i ≤ remVar γ (gridTime g i) * (gridTime g (i + 1) - gridTime g i) := h
    _ ≤ γ * g.mesh := mul_le_mul h1 h2 h3 hγ

/-- A sum over `[k₁, k₂)` of terms vanishing from `n` on is the sum over `[k₁, min(k₂, n))`. -/
theorem stb_sum_trim {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ i, n ≤ i → f i = 0) (k₁ k₂ : ℕ) :
    ∑ i ∈ Finset.Ico k₁ k₂, f i = ∑ i ∈ Finset.Ico k₁ (min k₂ n), f i := by
  refine (Finset.sum_subset (Finset.Ico_subset_Ico_right (min_le_left _ _)) ?_).symm
  intro i hi hni
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
  refine hf i ?_
  by_contra h
  exact hni (Finset.mem_Ico.2 ⟨h1, lt_min h2 (not_le.1 h)⟩)

end Clock

/-! ### Failure bounds of unions -/

section Union

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
  {P : Measure (GridSpace (Site l) n Ωs)} {a : ℕ}

local notation "JFB" => Return.JointFailureBound P (gridPast a)

omit [NeZero l] in
/-- A failure bound passes to subsets. -/
theorem stb_jfb_mono {A B : Set (GridSpace (Site l) n Ωs)} {r : ℝ} (hAB : A ⊆ B)
    (h : JFB B r) : JFB A r :=
  fun E hE => (measure_mono (Set.inter_subset_inter_right E hAB)).trans (h E hE)

omit [NeZero l] in
/-- A failure bound passes to larger rates. -/
theorem stb_jfb_le {A : Set (GridSpace (Site l) n Ωs)} {r r' : ℝ} (hr : r ≤ r')
    (h : JFB A r) : JFB A r' :=
  fun E hE => (h E hE).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _)

omit [NeZero l] in
/-- The failure bound of a union is at most the sum of the rates. -/
theorem stb_jfb_union {A B : Set (GridSpace (Site l) n Ωs)} {r r' : ℝ} (hr : 0 ≤ r)
    (hr' : 0 ≤ r') (h : JFB A r) (h' : JFB B r') :
    JFB (A ∪ B) (r + r') := by
  intro E hE
  rw [Set.inter_union_distrib_left, ENNReal.ofReal_add hr hr', add_mul]
  exact (measure_union_le _ _).trans (add_le_add (h E hE) (h' E hE))

omit [NeZero l] in
/-- The failure bound of a finite union is at most the sum of the rates. -/
theorem stb_jfb_iUnion {ι : Type*} [Fintype ι] {A : ι → Set (GridSpace (Site l) n Ωs)}
    {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i, JFB (A i) (r i)) :
    JFB (⋃ i, A i) (∑ i, r i) := by
  intro E hE
  rw [Set.inter_iUnion, ENNReal.ofReal_sum_of_nonneg fun i _ => hr i, Finset.sum_mul]
  exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => h i E hE)

end Union

/-! ### The stop and the coefficient processes -/

/-- The operator norm of the zero matrix is `0`. -/
theorem stb_opNorm_zero : opNorm (0 : Matrix (Site l) (Site l) ℂ) = 0 := by
  have e : {t : ℝ | 0 ≤ t ∧ OpNormLe (0 : Matrix (Site l) (Site l) ℂ) t} = Set.Ici 0 := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, and_iff_left_iff_imp]
    intro _ x
    simp only [Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero]
    positivity
  unfold opNorm
  rw [e, csInf_Ici]

section Coef

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The stop of stage `j` is a stopping index from `k_j` when the node condition at every node
is an event of the past at that node. -/
theorem stb_stop_isStopIdx (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (k : ℕ → ℕ)
    (j : ℕ) (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i}) :
    IsStopIdx (k j) (fun ω : GridSpace (Site l) n Ωs => stageStop (OK ω) k j) := by
  intro r
  by_cases hr : k (j + 1) - k j ≤ r
  · have e : {ω : GridSpace (Site l) n Ωs | stageStop (OK ω) k j ≤ r} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (stepTestProb_stop_le (OK ω) k j).trans hr
    rw [e]
    exact @MeasurableSet.univ _ (gridPast (k j + r))
  · have e : {ω : GridSpace (Site l) n Ωs | stageStop (OK ω) k j ≤ r} =
        ⋃ r' ∈ Finset.range (r + 1), {ω | OK ω (k j + r')}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff, Finset.mem_range,
        exists_prop]
      rw [← not_lt, stepTestProb_lt_stop_iff (OK ω) k j (not_le.1 hr)]
      push Not
      constructor
      · rintro ⟨r', hr', h⟩
        exact ⟨r', Nat.lt_succ_of_le hr', h⟩
      · rintro ⟨r', hr', h⟩
        exact ⟨r', Nat.le_of_lt_succ hr', h⟩
    rw [e]
    refine Finset.measurableSet_biUnion _ fun r' hr' => ?_
    have h := (hOK (k j + r')).compl
    exact gridPast_mono (by have := Finset.mem_range.1 hr'; omega) _ h

/-- The nodes `k_j ≤ i < k_j + τ` before the stop form an event of the past at `i`. -/
theorem stb_before_meas (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (k : ℕ → ℕ)
    (j : ℕ) (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i}) (i : ℕ) :
    MeasurableSet[gridPast i]
      {ω : GridSpace (Site l) n Ωs | k j ≤ i ∧ i < k j + stageStop (OK ω) k j} := by
  by_cases hi : k j ≤ i
  · have h := (stb_stop_isStopIdx OK k j hOK (i - k j)).compl
    rw [Nat.add_sub_cancel' hi] at h
    convert h using 1
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    omega
  · have e : {ω : GridSpace (Site l) n Ωs | k j ≤ i ∧ i < k j + stageStop (OK ω) k j} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => absurd h hi
    rw [e]
    exact @MeasurableSet.empty _ (gridPast i)

/-- The derivative coefficient `∂_{Z_y}F` of an observable of stage `j` at node `i`. -/
def stepTestBound_D (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) (i : ℕ) (y : Site l) :
    Matrix (Site l) (Site l) ℂ :=
  of fun a b => fderiv ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
    (gridX g (1 / 𝔪) i ω) (Pi.single y 1)

/-- The stopped primitive coefficient of an observable of stage `j`. -/
def stepTestBound_B (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (j : ℕ)
    (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) (i : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if k j ≤ i ∧ i < k j + stageStop (OK ω) k j then
    of fun a b => stepTestProb_dq (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
      (gridX g (1 / 𝔪) i ω) (Pi.single y 1)
  else 0

/-- The stopped chaos coefficient of the entry `(a, a')` of an observable of stage `j`. -/
def stepTestBound_H (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (j : ℕ)
    (X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ) (a a' : Site l) (i : ℕ)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if k j ≤ i ∧ i < k j + stageStop (OK ω) k j then
    of fun y y' => stepTestProb_dq2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a')
      (gridX g (1 / 𝔪) i ω) (Pi.single y 1) (Pi.single y' 1)
  else 0

variable (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
  (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ)
  (OK : GridSpace (Site l) n Ωs → ℕ → Prop) (j : ℕ)

/-- The stopped primitive coefficient is measurable for the past at its node. -/
theorem stb_B_meas (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0)
    (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i})
    {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ} (hX : stepTestProb_ObsBorel X)
    (i : ℕ) (y : Site l) :
    Measurable[gridPast i] (stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j X i y) := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  by_cases hi : k j ≤ i
  · refine Measurable.ite (stb_before_meas OK k j hOK i) ?_ measurable_const
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [of_apply]
    exact stepTestProb_dq_measurable (mα := gridPast i)
      (f := fun ω Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
      (fun ζ hζ => stp_meas_matrix.1
        (stepTestProb_obsFn_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV hY hi hX hζ) a b)
      (stp_gridX_measurable g (1 / 𝔪) le_rfl) _
  · have e : stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j X i y = fun _ => 0 := by
      funext ω
      simp only [stepTestBound_B, hi, false_and, ↓reduceIte]
    rw [e]
    exact measurable_const

/-- The stopped chaos coefficient is measurable for the past at its node. -/
theorem stb_H_meas (hk : Monotone k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0)
    (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i})
    {X : RespData l → RespData l → Matrix (Site l) (Site l) ℂ} (hX : stepTestProb_ObsBorel X)
    (a a' : Site l) (i : ℕ) :
    Measurable[gridPast i] (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j X a a' i) := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast i
  by_cases hi : k j ≤ i
  · refine Measurable.ite (stb_before_meas OK k j hOK i) ?_ measurable_const
    refine stp_meas_matrix.2 fun y y' => ?_
    simp only [of_apply]
    exact stepTestProb_dq2_measurable (mα := gridPast i)
      (f := fun ω Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a')
      (fun ζ hζ => stp_meas_matrix.1
        (stepTestProb_obsFn_measurable E 𝔪 𝔟 ρ m g c k hk hΦ hV hY hi hX hζ) a a')
      (stp_gridX_measurable g (1 / 𝔪) le_rfl) _ _
  · have e : stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j X a a' i = fun _ => 0 := by
      funext ω
      simp only [stepTestBound_H, hi, false_and, ↓reduceIte]
    rw [e]
    exact measurable_const

end Coef

/-! ### The failure bound of a generic stage test -/

section Fail

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The steps of `[a, b)` with `a, b ≤ c` sum to at most `s_c − s_a`. -/
theorem stb_sum_step (g : GridNodes n) {a b c : ℕ} (hac : a ≤ c) (hbc : b ≤ c) :
    ∑ i ∈ Finset.Ico a b, (gridTime g (i + 1) - gridTime g i) ≤ gridTime g c - gridTime g a := by
  rcases le_or_gt a b with hab | hab
  · rw [stb_tele (fun i => gridTime g i) hab]
    linarith [stb_time_mono g hbc]
  · rw [Finset.Ico_eq_empty_of_le hab.le, Finset.sum_empty]
    linarith [stb_time_mono g hac]

/-- The failure bound of the generic stopped test of stage `j`: the draws, the primitives of the
observables `obs` and the chaos sums of the entries of the observables `obsχ`, under the bracket
`v_i∑_y‖∂_yF w‖² ≤ θΔs_i‖w‖²` of `obs` and the Hessian cap `K` of `obsχ` at the nodes before the
stop, with `T` bounding the length of the stage and `M` the step variances. -/
theorem stb_stageFail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) (h𝔪 : 0 < 𝔪)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i})
    (obs obsχ : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ))
    (hobs : ∀ X ∈ obs, stepTestProb_ObsBorel X) (hobsχ : ∀ X ∈ obsχ, stepTestProb_ObsBorel X)
    {tol tolχ θ T K M : ℝ} (j : ℕ) (htol : 0 < tol) (htolχ : 0 < tolχ) (hθ : 0 < θ)
    (hT : 0 < T) (hTj : gridTime g (k (j + 1)) - gridTime g (k j) ≤ T)
    (hM : ∀ i, g.stepVarN (1 / 𝔪) i ≤ M)
    (hd : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω))
    (hd2 : ∀ X ∈ obsχ, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b)
        (gridX g (1 / 𝔪) i ω))
    (hbr : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2)
    (hhess : ∀ X ∈ obsχ, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j →
      ∀ a a' y y' : Site l,
        ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a' y y'‖ ≤ K) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      {ω | StageTestOK E 𝔪 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j}ᶜ
      ((2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
          Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
        obs.length * (2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * (θ * T)))) +
        obsχ.length * (Fintype.card (Site l) ^ 2 *
          (8 * (M * (1 / 𝔪) * Fintype.card (Site l) ^ 2 * K ^ 2) / tolχ ^ 2))) := by
  classical
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  set τ : GridSpace (Site l) n Ωs → ℕ := fun ω => stageStop (OK ω) k j with hτdef
  have hτ : IsStopIdx (k j) τ := stb_stop_isStopIdx OK k j hOK
  have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  have hb : ∀ ω, k j + τ ω ≤ k (j + 1) := fun ω => by
    have := stepTestProb_stop_le (OK ω) k j
    simp only [hτdef]
    omega
  have hv0 : ∀ i, 0 ≤ g.stepVarN (1 / 𝔪) i := fun i => (stb_stepVar g hγ.le i).1
  have hvn : ∀ i, n ≤ i → g.stepVarN (1 / 𝔪) i = 0 := fun i hi => by
    simp [GridNodes.stepVarN, not_lt.2 hi]
  have hM0 : 0 ≤ M := (hv0 0).trans (hM 0)
  have hθT : 0 < θ * T := mul_pos hθ hT
  set σ := Real.sqrt (θ * T) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hθT
  have hσ2 : σ ^ 2 = θ * T := Real.sq_sqrt hθT.le
  set N2 : ℝ := (Fintype.card (Site l) : ℝ) ^ 2 with hN2
  have hσ₂0 : 0 ≤ M * (1 / 𝔪) * N2 * K ^ 2 := by positivity
  set σ₂ := Real.sqrt (M * (1 / 𝔪) * N2 * K ^ 2) with hσ₂def
  have hσ₂2 : σ₂ ^ 2 = M * (1 / 𝔪) * N2 * K ^ 2 := Real.sq_sqrt hσ₂0
  -- the coefficients agree with the derivatives before the stop
  have hBD : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + τ ω → ∀ y,
      stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j X i y ω = stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y := by
    intro X hX ω i h1 h2 y
    have hc : k j ≤ i ∧ i < k j + stageStop (OK ω) k j := ⟨h1, h2⟩
    simp only [stepTestBound_B, stepTestBound_D, hc, and_self, ↓reduceIte]
    ext a b
    simp only [of_apply]
    exact stepTestProb_dq_eq (hd X hX ω i h1 h2 a b) _
  have hHH : ∀ X ∈ obsχ, ∀ ω i, k j ≤ i → i < k j + τ ω → ∀ a a',
      stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j X a a' i ω =
        stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a' := by
    intro X hX ω i h1 h2 a a'
    have hc : k j ≤ i ∧ i < k j + stageStop (OK ω) k j := ⟨h1, h2⟩
    simp only [stepTestBound_H, stageHess, hc, and_self, ↓reduceIte]
    ext y y'
    simp only [of_apply]
    exact stepTestProb_dq2_eq (hd2 X hX ω i h1 h2 a a') _ _
  -- the three families of bad sets
  have hDr := condDraw_test (l := l) P g hγ (k j) (k (j + 1))
  have hPr : ∀ t : Fin obs.length, Return.JointFailureBound (gridMeasure (ι := Site l) P)
      (gridPast (k j))
      {ω | ∃ k₁ k₂ : ℕ, k j ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (k j + τ ω) n ∧
        tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j (obs.get t) i y ω)}
      (2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2))) := by
    intro t
    have hX : obs.get t ∈ obs := List.get_mem _ _
    have hcap : ∀ (ω : GridSpace (Site l) n Ωs) (w : Site l → ℂ),
        (∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j (obs.get t) i y ω *ᵥ w) p‖ ^ 2 ≤
            σ ^ 2 * ∑ p, ‖w p‖ ^ 2) ∧
        ∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j (obs.get t) i y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
            σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
      intro ω w
      have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hst := stb_sum_step g hkj.le ((min_le_left (k j + τ ω) n).trans (hb ω))
      have hfin : θ * (∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n),
          (gridTime g (i + 1) - gridTime g i)) * ∑ p, ‖w p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
        rw [hσ2]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hst.trans hTj) hθ.le) hW0
      have hmem : ∀ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), k j ≤ i ∧ i < k j + τ ω :=
        fun i hi => ⟨(Finset.mem_Ico.1 hi).1, (Finset.mem_Ico.1 hi).2.trans_le (min_le_left _ _)⟩
      refine ⟨le_trans ?_ hfin, le_trans ?_ hfin⟩
      · refine le_trans (Finset.sum_le_sum (g := fun i =>
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2) fun i hi => ?_)
          (le_of_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]))
        obtain ⟨h1, h2⟩ := hmem i hi
        simp only [hBD _ hX ω i h1 h2]
        exact (hbr _ hX ω i h1 h2 w).1
      · refine le_trans (Finset.sum_le_sum (g := fun i =>
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2) fun i hi => ?_)
          (le_of_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]))
        obtain ⟨h1, h2⟩ := hmem i hi
        simp only [hBD _ hX ω i h1 h2]
        exact (hbr _ hX ω i h1 h2 w).2
    exact condPrim_test P g hγ hσ htol.le (k j) _
      (fun i y => stb_B_meas E 𝔪 𝔟 ρ m g c k OK j hk.monotone hΦ hV hY hOK (hobs _ hX) i y)
      τ hτ (fun ω w => (hcap ω w).1) (fun ω w => (hcap ω w).2)
  have hCh : ∀ (t : Fin obsχ.length) (a a' : Site l),
      Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      {ω | ∃ k₁ k₂ : ℕ, k j ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (k j + τ ω) n ∧
        tolχ ≤ ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω).trace)‖}
      (8 * σ₂ ^ 2 / tolχ ^ 2) := by
    intro t a a'
    have hX : obsχ.get t ∈ obsχ := List.get_mem _ _
    refine condChaos_test P g hγ htolχ (k j) _
      (fun i => stb_H_meas E 𝔪 𝔟 ρ m g c k OK j hk.monotone hΦ hV hY hOK (hobsχ _ hX) a a' i)
      τ hτ fun ω => ?_
    have hK0 : ∀ i y y', ‖stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω y y'‖ ≤ K ∨
        stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω = 0 := by
      intro i y y'
      by_cases h : k j ≤ i ∧ i < k j + τ ω
      · left
        rw [hHH _ hX ω i h.1 h.2]
        exact hhess _ hX ω i h.1 h.2 a a' y y'
      · right
        simp only [stepTestBound_H]
        have h' : ¬ (k j ≤ i ∧ i < k j + stageStop (OK ω) k j) := h
        simp only [h', ↓reduceIte]
    have hKK : ∀ i,
        ∑ y, ∑ y', ‖stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω y y'‖ ^ 2 ≤
        N2 * K ^ 2 := by
      intro i
      calc ∑ y, ∑ y', ‖stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω y y'‖ ^ 2 ≤
          ∑ _y : Site l, ∑ _y' : Site l, K ^ 2 := by
            refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
            rcases hK0 i y y' with h | h
            · exact pow_le_pow_left₀ (norm_nonneg _) h 2
            · rw [h]
              simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]
              positivity
        _ = N2 * K ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN2]
            ring
    calc ∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN (1 / 𝔪) i ^ 2 *
          ∑ y, ∑ y', ‖stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω y y'‖ ^ 2 ≤
        ∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN (1 / 𝔪) i * (M * (N2 * K ^ 2)) :=
          Finset.sum_le_sum fun i _ => by
            rw [sq, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (hv0 i)
            exact mul_le_mul (hM i) (hKK i) (Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _) hM0
      _ = (∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN (1 / 𝔪) i) *
          (M * (N2 * K ^ 2)) := by rw [Finset.sum_mul]
      _ ≤ (1 / 𝔪) * (M * (N2 * K ^ 2)) :=
          mul_le_mul_of_nonneg_right (stb_sum_stepVar g hγ.le _ _) (by positivity)
      _ = σ₂ ^ 2 := by rw [hσ₂2]; ring
  -- the inclusion
  have hsub : {ω | StageTestOK E 𝔪 𝔟 ρ m g c k OK obs obsχ tol tolχ ω j}ᶜ ⊆
      {ω | ∃ i, k j ≤ i ∧ i < k (j + 1) ∧ i < n ∧ ∃ y,
        g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ)) < |drawAt ω i y|} ∪
      (⋃ t : Fin obs.length, {ω | ∃ k₁ k₂ : ℕ, k j ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (k j + τ ω) n ∧
        tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) •
            stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j (obs.get t) i y ω)}) ∪
      (⋃ t : Fin obsχ.length, ⋃ a : Site l, ⋃ a' : Site l,
        {ω | ∃ k₁ k₂ : ℕ, k j ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (k j + τ ω) n ∧
        tolχ ≤ ‖∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω).trace)‖}) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨hnD, hnP⟩, hnC⟩ := hnot
    apply hω
    refine ⟨fun i h1 h2 h3 y => ?_, fun X hX k₁ k₂ h1 h2 h3 => ?_,
      fun X hX k₁ k₂ h1 h2 h3 a a' => ?_⟩
    · by_contra h
      exact hnD ⟨i, h1, lt_of_lt_of_le h2 (hb ω), h3, y, not_le.1 h⟩
    · obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hX
      by_contra h
      have h' := not_le.1 h
      have e1 : gridPrimitive g (1 / 𝔪) (stageObsFn E 𝔪 𝔟 ρ m g c k ω j (obs.get t)) ω k₁ k₂ =
          ∑ i ∈ Finset.Ico k₁ (min k₂ n), ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
            ∑ y, ((drawAt ω i y : ℝ) : ℂ) •
              stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j (obs.get t) i y ω := by
        unfold gridPrimitive
        rw [stb_sum_trim (n := n) _ (fun i hi => by rw [hvn i hi]; simp) k₁ k₂]
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
        have hib : i < k j + τ ω := lt_of_lt_of_le (hi2.trans_le (min_le_left _ _)) h3
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hBD _ hX ω i (h1.trans hi1) hib]
        rfl
      rw [e1] at h'
      by_cases h12 : k₁ ≤ min k₂ n
      · exact hnP t ⟨k₁, min k₂ n, h1, h12, min_le_min_right n h3, h'.le⟩
      · rw [Finset.Ico_eq_empty_of_le (not_le.1 h12).le, Finset.sum_empty, stb_opNorm_zero] at h'
        linarith
    · obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hX
      by_contra h
      have h' := not_le.1 h
      have e1 : ∑ i ∈ Finset.Ico k₁ k₂, ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j (obsχ.get t) i) (gridX g (1 / 𝔪) i ω)
              a a' *ᵥ fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j (obsχ.get t) i) (gridX g (1 / 𝔪) i ω)
              a a').trace) =
          ∑ i ∈ Finset.Ico k₁ (min k₂ n), ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω).trace) := by
        rw [stb_sum_trim (n := n) _ (fun i hi => by rw [hvn i hi]; simp) k₁ k₂]
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
        have hib : i < k j + τ ω := lt_of_lt_of_le (hi2.trans_le (min_le_left _ _)) h3
        rw [hHH _ hX ω i (h1.trans hi1) hib]
      have h'' : tolχ < ‖∑ i ∈ Finset.Ico k₁ (min k₂ n), ((g.stepVarN (1 / 𝔪) i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ
            (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stepTestBound_H E 𝔪 𝔟 ρ m g c k OK j (obsχ.get t) a a' i ω).trace)‖ := by
        rw [← e1]
        exact h'
      by_cases h12 : k₁ ≤ min k₂ n
      · exact hnC t a a' ⟨k₁, min k₂ n, h1, h12, min_le_min_right n h3, h''.le⟩
      · rw [Finset.Ico_eq_empty_of_le (not_le.1 h12).le, Finset.sum_empty, norm_zero] at h''
        linarith
  -- the union bound
  have hr1 : 0 ≤ 2 * (Fintype.card (Site l) : ℝ) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := by
    positivity
  have hr2 : 0 ≤ 8 * σ₂ ^ 2 / tolχ ^ 2 := by positivity
  have hr0 : 0 ≤ 2 * (Fintype.card (Site l) : ℝ) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
      Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) := by positivity
  have hU := stb_jfb_union (by positivity) (by positivity)
    (stb_jfb_union hr0 (by positivity) hDr (stb_jfb_iUnion (fun _ => hr1) hPr))
    (stb_jfb_iUnion (fun _ => by positivity) fun t =>
      stb_jfb_iUnion (fun _ => by positivity) fun a =>
        stb_jfb_iUnion (fun _ => hr2) fun a' => hCh t a a')
  refine stb_jfb_le (le_of_eq ?_) (stb_jfb_mono hsub hU)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hσ2, hσ₂2, hN2]
  ring

end Fail

/-! ### Brackets from operator bounds -/

section Bracket

/-- Cauchy–Schwarz for the counting pairing. -/
theorem stb_dot_cs (x y : Site l → ℂ) :
    ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ a, ‖x a‖ ^ 2) * Real.sqrt (∑ a, ‖y a‖ ^ 2) := by
  calc ‖star x ⬝ᵥ y‖ ≤ ∑ a, ‖x a‖ * ‖y a‖ := by
        simp only [dotProduct, Pi.star_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- `‖M‖ ≤ t` in the square-root form. -/
theorem stb_op_sqrt {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (ht : 0 ≤ t)
    (h : OpNormLe M t) (x : Site l → ℂ) :
    Real.sqrt (∑ a, ‖(M *ᵥ x) a‖ ^ 2) ≤ t * Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (sq_nonneg t)]
  exact Real.sqrt_le_sqrt (h x)

/-- `∑_y‖B_yw‖² ≤ t‖w‖²` from `‖∑_y B_y^*B_y‖ ≤ t`. -/
theorem stb_bracket {ι : Type*} [Fintype ι] (B : ι → Matrix (Site l) (Site l) ℂ) {t : ℝ}
    (ht : 0 ≤ t) (h : OpNormLe (∑ y, (B y)ᴴ * B y) t) (w : Site l → ℂ) :
    ∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 ≤ t * ∑ p, ‖w p‖ ^ 2 := by
  have hsd : ∀ v : Site l → ℂ, star v ⬝ᵥ v = ((∑ p, ‖v p‖ ^ 2 : ℝ) : ℂ) := fun v => by
    simp [dotProduct, Complex.conj_mul']
  have e : star w ⬝ᵥ ((∑ y, (B y)ᴴ * B y) *ᵥ w) =
      ((∑ y, ∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_mulVec, dotProduct_sum]
    have : ∀ y, star w ⬝ᵥ (((B y)ᴴ * B y) *ᵥ w) = ((∑ p, ‖(B y *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) :=
      fun y => by rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hsd]
    simp only [this]
    push_cast
    rfl
  have h0 : 0 ≤ ∑ a, ‖w a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ‖star w ⬝ᵥ ((∑ y, (B y)ᴴ * B y) *ᵥ w)‖ ≤ t * ∑ a, ‖w a‖ ^ 2 := by
    calc _ ≤ Real.sqrt (∑ a, ‖w a‖ ^ 2) *
          Real.sqrt (∑ a, ‖((∑ y, (B y)ᴴ * B y) *ᵥ w) a‖ ^ 2) := stb_dot_cs _ _
      _ ≤ Real.sqrt (∑ a, ‖w a‖ ^ 2) * (t * Real.sqrt (∑ a, ‖w a‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (stb_op_sqrt ht h w) (Real.sqrt_nonneg _)
      _ = t * (Real.sqrt (∑ a, ‖w a‖ ^ 2) * Real.sqrt (∑ a, ‖w a‖ ^ 2)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt h0]
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans h2

/-- The bracket of the coefficients `D_y` with noise `√β D_y` of bracket `≤ t`: when
`v ≤ βΔs`, `v∑_y‖D_yw‖² ≤ tΔs‖w‖²`. -/
theorem stb_br {ι : Type*} [Fintype ι] (D : ι → Matrix (Site l) (Site l) ℂ)
    {β v Δs t : ℝ} (hβ : 0 < β) (hv : v ≤ β * Δs) (hΔs : 0 ≤ Δs) (ht : 0 ≤ t)
    (h : OpNormLe (∑ y, (((Real.sqrt β : ℝ) : ℂ) • D y)ᴴ * (((Real.sqrt β : ℝ) : ℂ) • D y)) t)
    (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖(D y *ᵥ w) p‖ ^ 2 ≤ t * Δs * ∑ p, ‖w p‖ ^ 2 := by
  have h1 := stb_bracket _ ht h w
  have e : ∀ y p, ‖((((Real.sqrt β : ℝ) : ℂ) • D y) *ᵥ w) p‖ ^ 2 = β * ‖(D y *ᵥ w) p‖ ^ 2 :=
    fun y p => by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hβ.le]
  simp only [e, ← Finset.mul_sum] at h1
  have h0 : 0 ≤ ∑ y, ∑ p, ‖(D y *ᵥ w) p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc v * ∑ y, ∑ p, ‖(D y *ᵥ w) p‖ ^ 2 ≤ β * Δs * ∑ y, ∑ p, ‖(D y *ᵥ w) p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hv h0
    _ = Δs * (β * ∑ y, ∑ p, ‖(D y *ᵥ w) p‖ ^ 2) := by ring
    _ ≤ Δs * (t * ∑ p, ‖w p‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hΔs
    _ = t * Δs * ∑ p, ‖w p‖ ^ 2 := by ring

/-- The adjoint form of `stb_br`, from the bound of `∑_y B_yB_y^*`. -/
theorem stb_br' {ι : Type*} [Fintype ι] (D : ι → Matrix (Site l) (Site l) ℂ)
    {β v Δs t : ℝ} (hβ : 0 < β) (hv : v ≤ β * Δs) (hΔs : 0 ≤ Δs) (ht : 0 ≤ t)
    (h : OpNormLe (∑ y, (((Real.sqrt β : ℝ) : ℂ) • D y) * (((Real.sqrt β : ℝ) : ℂ) • D y)ᴴ) t)
    (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖((D y)ᴴ *ᵥ w) p‖ ^ 2 ≤ t * Δs * ∑ p, ‖w p‖ ^ 2 := by
  refine stb_br (fun y => (D y)ᴴ) hβ hv hΔs ht ?_ w
  have e : ∀ y, (((Real.sqrt β : ℝ) : ℂ) • (D y)ᴴ)ᴴ * (((Real.sqrt β : ℝ) : ℂ) • (D y)ᴴ) =
      (((Real.sqrt β : ℝ) : ℂ) • D y) * (((Real.sqrt β : ℝ) : ℂ) • D y)ᴴ := fun y => by
    simp only [conjTranspose_smul, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_ofReal]
  simp only [e]
  exact h

end Bracket

/-! ### Second derivatives in the potential -/

section Affine

variable {F' G' H' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G']
  [NormedSpace ℝ G'] [NormedAddCommGroup H'] [NormedSpace ℝ H']

/-- The iterated derivative of `y ↦ X(Ly + c)` at a point where `X` is smooth on an open set. -/
theorem stb_iFD_affine (L : F' →L[ℝ] G') (c : G') {X : G' → H'} {W : Set G'}
    (hW : IsOpen W) {n : WithTop ℕ∞} (hX : ContDiffOn ℝ n X W) {x : F'} (hx : L x + c ∈ W)
    {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ n) :
    iteratedFDeriv ℝ i (fun y => X (L y + c)) x =
      (iteratedFDeriv ℝ i X (L x + c)).compContinuousLinearMap (fun _ => L) := by
  have hW' : IsOpen ((· + c) ⁻¹' W) := hW.preimage (continuous_id.add continuous_const)
  have hX' : ContDiffOn ℝ n (fun z => X (z + c)) ((· + c) ⁻¹' W) :=
    hX.comp (contDiff_id.add contDiff_const).contDiffOn (fun z hz => hz)
  have hpre : IsOpen (L ⁻¹' ((· + c) ⁻¹' W)) := hW'.preimage L.continuous
  have hx' : x ∈ L ⁻¹' ((· + c) ⁻¹' W) := hx
  have hx'' : L x ∈ (· + c) ⁻¹' W := hx
  have e : (fun y => X (L y + c)) = (fun z => X (z + c)) ∘ L := rfl
  rw [e, ← iteratedFDerivWithin_of_isOpen i hpre hx',
    L.iteratedFDerivWithin_comp_right hX' hW'.uniqueDiffOn hpre.uniqueDiffOn hx'' hi,
    iteratedFDerivWithin_of_isOpen i hW' hx'', iteratedFDeriv_comp_add_right]

end Affine

/-- A second-order coefficient in `Z` is at most the norm of the full second derivative. -/
theorem stb_quad_le {F : (Site l → ℝ) × ℝ → ℂ} {W : Set ((Site l → ℝ) × ℝ)}
    (hW : IsOpen W) (hF : ContDiffOn ℝ 3 F W) {p : (Site l → ℝ) × ℝ} (hp : p ∈ W)
    (y y' : Site l) :
    ‖iteratedFDeriv ℝ 2 (fun Z => F (Z, p.2)) p.1 ![Pi.single y 1, Pi.single y' 1]‖ ≤
      ‖iteratedFDeriv ℝ 2 F p‖ := by
  have e : (fun Z => F (Z, p.2)) =
      fun Z => F (ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ Z + ((0 : Site l → ℝ), p.2)) := by
    funext Z
    simp
  have hx : ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ p.1 + ((0 : Site l → ℝ), p.2) = p := by
    simp
  rw [e, stb_iFD_affine _ _ hW hF (by rw [hx]; exact hp) (by norm_num),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hx]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  have hn : ∀ i, ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ
      (![Pi.single y 1, Pi.single y' 1] i)‖ = 1 := by
    intro i
    fin_cases i <;> simp [Prod.norm_def, Pi.norm_single]
  have hp1 : ∏ i, ‖ContinuousLinearMap.inl ℝ (Site l → ℝ) ℝ
      (![Pi.single y 1, Pi.single y' 1] i)‖ = 1 := by
    simp only [hn, Finset.prod_const_one]
  rw [hp1, mul_one]

/-! ### The node -/

/-- The conclusion of `baseStep_branch` at `C₀ = 4/3` with the constants `C_d`, `A`. -/
def stepTestBound_Branch (Cd A : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (H0 : Matrix (Site L) (Site L) ℂ) (E γ V ρ : ℝ)
      (p : (Site L → ℝ) × ℝ) (ν₀ : Site L → ℂ),
    RealSym H0 → 0 < γ → (L : ℝ) ^ 2 ≤ V → (remVar γ p.2)⁻¹ ≤ V →
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν₀ →
    InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) (4 / 3) →
    FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν₀) p) V →
    0 < ρ → ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) →
    let U : Set ((Site L → ℝ) × ℝ) := {q | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ}
    let ν : (Site L → ℝ) × ℝ → Site L → ℂ := fun q => (baseStep H0 E γ ρ q ν₀).getD 0
    IsBranch' H0 E γ ν U ∧ p ∈ U ∧ ν p = ν₀ ∧
      (∀ q ∈ U, baseStep H0 E γ ρ q ν₀ = some (ν q) ∧ ∀ x, ‖ν q x - ν₀ x‖ ≤ ρ / 2) ∧
      (∀ q ∈ U, InvBound (branchData' H0 (1 / γ) E γ ν q) (2 * (4 / 3))) ∧
      ∀ q ∈ U, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j ν q‖ ≤ Cd * V ^ A ∧
        ∀ a b : Site L,
          ‖iteratedFDeriv ℝ j (fun q' => (branchData' H0 (1 / γ) E γ ν q').G a b) q‖ ≤
            Cd * V ^ A

/-- `baseStep_branch` at `C₀ = 4/3`. -/
theorem stb_branch_ex : ∃ Cd A : ℝ, 0 < Cd ∧ 0 ≤ A ∧ stepTestBound_Branch Cd A :=
  baseStep_branch (4 / 3) (by norm_num)

/-- The continuation branch of a node from its realized root. -/
def stepTestBound_nu (H0 : Matrix (Site l) (Site l) ℂ) (E γ ρ : ℝ) (ν₀ : Site l → ℂ)
    (q : (Site l → ℝ) × ℝ) : Site l → ℂ :=
  (baseStep H0 E γ ρ q ν₀).getD 0

/-- The step ball of a node. -/
def stepTestBound_U (V ρ : ℝ) (p : (Site l → ℝ) × ℝ) : Set ((Site l → ℝ) × ℝ) :=
  {q | ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ}

section Node

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- At a node of stage `j` where the node condition holds, under the numerical hypotheses of the
node lemma and Proposition 7 [cl:out], the local data of the node is the base data along the
continuation branch, the branch is a `C³` branch on the step ball, the frozen data is the base
data at the node, and the branch has the primitive caps `T = (C_d + 16)V^{A+2}`. -/
theorem stb_node {Cd A : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A)
    (E 𝔪 𝔟 ρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hji : k j ≤ i) (hij : i < k (j + 1))
    (hord : stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V) (hρ : 0 < ρ)
    (hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ)) :
    RealSym (stageBase m.im c ω (j + 1)) ∧
    IsBranch' (stageBase m.im c ω (j + 1)) E (1 / 𝔪)
      (stepTestBound_nu (stageBase m.im c ω (j + 1)) E (1 / 𝔪) ρ
        ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0))
      (stepTestBound_U V ρ (gridX g (1 / 𝔪) i ω, gridTime g i)) ∧
    (gridX g (1 / 𝔪) i ω, gridTime g i) ∈ stepTestBound_U V ρ (gridX g (1 / 𝔪) i ω, gridTime g i) ∧
    stageData E 𝔪 𝔟 ρ m g c k ω i = baseBranch (stageBase m.im c ω (j + 1)) E (1 / 𝔪) m.im
      (stepTestBound_nu (stageBase m.im c ω (j + 1)) E (1 / 𝔪) ρ
        ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0))
      (gridX g (1 / 𝔪) i ω, gridTime g i) ∧
    (∀ Z, stageLocal E 𝔪 𝔟 ρ m g c k ω j i Z = baseBranch (stageBase m.im c ω (j + 1)) E (1 / 𝔪)
      m.im (stepTestBound_nu (stageBase m.im c ω (j + 1)) E (1 / 𝔪) ρ
        ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0)) (Z, gridTime g i)) ∧
    BaseExpand_Prim (stageBase m.im c ω (j + 1)) E (1 / 𝔪)
      (stepTestBound_nu (stageBase m.im c ω (j + 1)) E (1 / 𝔪) ρ
        ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0))
      (stepTestBound_U V ρ (gridX g (1 / 𝔪) i ω, gridTime g i)) V ((Cd + 16) * V ^ (A + 2)) := by
  obtain ⟨hRS, hroot, hinv, hcap, hdat⟩ := stepTestProb_node E 𝔪 𝔟 ρ CP Bs C ϑ V m g c k ω j i hk
    h𝔪 hY h𝔟 hji hij hord hQ hδ hVm
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  have H := hbr l (stageBase m.im c ω (j + 1)) E (1 / 𝔪) V ρ
    (gridX g (1 / 𝔪) i ω, gridTime g i) ((stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0) hRS hγ hV hβV
    hroot hinv hcap hρ hρle
  set H0 := stageBase m.im c ω (j + 1) with hH0
  set ν₀ := (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  have hbranch : IsBranch' H0 E (1 / 𝔪) (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀)
      (stepTestBound_U V ρ p) := H.1
  have hpU : p ∈ stepTestBound_U V ρ p := H.2.1
  have hνp : stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ p = ν₀ := H.2.2.1
  have hstep : ∀ q ∈ stepTestBound_U V ρ p, ∀ x,
      ‖stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ q x - ν₀ x‖ ≤ ρ / 2 :=
    fun q hq => (H.2.2.2.1 q hq).2
  have hder : ∀ q ∈ stepTestBound_U V ρ p, ∀ j ∈ Finset.Icc 1 3,
      ‖iteratedFDeriv ℝ j (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀) q‖ ≤ Cd * V ^ A ∧
      ∀ a b : Site l, ‖iteratedFDeriv ℝ j
        (fun q' => (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪)
          (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀) q').G a b)
          q‖ ≤ Cd * V ^ A := H.2.2.2.2.2
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hV1 : 1 ≤ V := (one_le_pow₀ hl1).trans hV
  have hV0 : 0 < V := by linarith
  have hV18 : V ^ (-18 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num)
  have hρ1 : ρ ≤ 1 / 1000 := by
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 / (1000 * (4 / 3)) * 1 := by gcongr
      _ ≤ 1 / 1000 := by norm_num
  have hρV : ρ ≤ V⁻¹ := by
    have h1 : V ^ (-18 : ℝ) ≤ V ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    calc ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := hρle
      _ ≤ 1 * V ^ (-18 : ℝ) := by gcongr; norm_num
      _ ≤ V⁻¹ := by rw [one_mul]; exact h1
  have hds : ∀ q ∈ stepTestBound_U V ρ p, |q.2 - p.2| < 1 / 2 := by
    intro q hq
    have h1 : 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / 2 := by
      calc 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ ≤ 1 / (1000 * (4 / 3)) * 1 * 1 := by
            gcongr
            linarith
        _ ≤ 1 / 2 := by norm_num
    have h2 : 0 ≤ ‖q.1 - p.1‖ := norm_nonneg _
    have h3 : ‖q.1 - p.1‖ + |q.2 - p.2| < 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ := hq
    linarith
  have hP := (be_prim (H0 := H0) (E := E) (γ := 1 / 𝔪) (V := V) (ρ := ρ) (p := p) (ν₀ := ν₀)
    (ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀) (U := stepTestBound_U V ρ p) (Cd := Cd) (A := A)
    hRS hγ hV hβV hroot hcap hρV hCd hA hbranch hds hstep hder).1
  refine ⟨hRS, hbranch, hpU, ?_, fun Z => rfl, hP⟩
  rw [hdat]
  change baseData H0 E (1 / 𝔪) m.im p ν₀ =
    baseData H0 E (1 / 𝔪) m.im p (stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ p)
  rw [hνp]

end Node

/-! ### The bracket and the Hessian of the smoothing observables at a node -/

/-- The conclusion of Proposition 7 [cl:out] for `Q` and `𝒫^♮` (`cl_analytic'` at `C₀ = 4/3`). -/
def stepTestBound_Analytic (C a : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (H0 : Matrix (Site L) (Site L) ℂ) (E γ Y 𝔟 : ℝ)
      (ν : (Site L → ℝ) × ℝ → Site L → ℂ)
      (U : Set ((Site L → ℝ) × ℝ)) (p : (Site L → ℝ) × ℝ), BranchState' H0 E γ Y a (4 / 3) 𝔟 ν U p →
    let d := baseBranch H0 E γ Y ν p
    let ε := d.J 0 / d.m
    ∀ X : (Site L → ℝ) × ℝ → Matrix (Site L) (Site L) ℂ,
      (X = (fun p' => analyticQ (baseBranch H0 E γ Y ν p').G (baseBranch H0 E γ Y ν p').β) ∨
        X = fun p' => pNat (baseBranch H0 E γ Y ν p')) →
      OpNormLe (genM γ X p - (-X p + X p * X p)) (C * (supNorm d.v + Real.sqrt ε + ε)) ∧
      OpNormLe (∑ j, (noiseM γ X p j)ᴴ * noiseM γ X p j) (C * (ε ^ (2 / 3 : ℝ) + ε)) ∧
      OpNormLe (∑ j, noiseM γ X p j * (noiseM γ X p j)ᴴ) (C * (ε ^ (2 / 3 : ℝ) + ε))

/-- `cl_analytic'` at `C₀ = 4/3`. -/
theorem stb_analytic_ex {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ stepTestBound_Analytic C a :=
  cl_analytic' (4 / 3) a (by norm_num) ha

/-- Operator bounds pass to larger constants. -/
theorem stb_op_mono {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (ht : 0 ≤ t)
    (htt : t ≤ t') (h : OpNormLe M t) : OpNormLe M t' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htt 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

section SmNode

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- At a node before the stop, the observables `Q`, `𝒫^♮` of the smoothing family have the
bracket `v_i∑_y‖∂_yF w‖² ≤ θΔs_i‖w‖²` (and its adjoint form) with `θ = 2C𝔟^{−d/18}`, from
Proposition 7 [cl:out] and the lines `J₀ ≤ B ≤ K𝔟^{−d/12}` of (14.2) [wa:ordinary], and their
Hessians in the potential have entries at most `128T³`, `T = (C_d + 16)V^{A+2}`. -/
theorem stb_sm_node {Cd A Can a : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A)
    (hCan : stepTestBound_Analytic Can a) (hCan0 : 0 < Can)
    (E 𝔪 𝔟 ρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hji : k j ≤ i) (hij : i < k (j + 1))
    (hord : stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) (hV : (l : ℝ) ^ 2 ≤ V)
    (hβV : (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V) (hρ : 0 < ρ)
    (hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ))
    (hPS : PolySize (stageData E 𝔪 𝔟 ρ m g c k ω i) 𝔟 a) :
    ∀ X ∈ smObs (l := l),
      (∀ w : Site l → ℂ,
        g.stepVarN (1 / 𝔪) i *
            ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2 ∧
        g.stepVarN (1 / 𝔪) i *
            ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
          Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
            ∑ p, ‖w p‖ ^ 2) ∧
      ∀ a a' y y' : Site l,
        ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a' y y'‖ ≤
          128 * ((Cd + 16) * V ^ (A + 2)) ^ 3 := by
  obtain ⟨hRS, hbranch, hpU, hdat, hloc, hP⟩ := stb_node hCd hA hbr E 𝔪 𝔟 ρ CP Bs C ϑ V m g c k
    ω j i hk h𝔪 hY h𝔟 hji hij hord hQ hδ hVm hV hβV hρ hρle
  set H0 := stageBase m.im c ω (j + 1) with hH0
  set ν₀ := (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set U := stepTestBound_U V ρ p with hU
  set d := stageData E 𝔪 𝔟 ρ m g c k ω i with hd
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  obtain ⟨-, hO⟩ := hord
  have hO' : OrdScalar d (clData E (1 / 𝔪) m.im (0, 0) fun _ => m)
      ((clData E (1 / 𝔪) m.im (0, 0) fun _ => m).β / (clData E (1 / 𝔪) m.im (0, 0) fun _ => m).m)
      (gridTime g i) m 𝔟 (Real.log 𝔪) (capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i))
      CP C (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)) := hO
  -- the inverse bound of the frozen data
  have hy : ∀ x, 0 < d.y x := by
    intro x
    have h1 := hO'.1 x
    have h2 : (m / (m.im : ℂ)).im = 1 := by
      rw [Complex.div_ofReal_im, div_self hY.ne']
    have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
    rw [Complex.sub_im, h2] at h3
    have := (abs_le.1 (h3.trans (h1.trans hδ))).1
    change 0 < (d.ν x).im
    linarith
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (hPS.2.1 x).1
  have hm0 : 0 < d.m := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hPS.2.2.1
  have hh : 0 < d.h := by
    have h1 := hmass (Classical.arbitrary _)
    unfold RespData.mass at h1
    exact pos_of_mul_pos_left h1 (sq_nonneg _)
  have hQd : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    stb_op_mono (Real.rpow_nonneg (by linarith) _) hQ hO'.2.2.2.1
  have hinv : InvBound d (4 / 3) := (invBound_iff_opNormLe d (4 / 3) hh hy).mpr (stp_invCap hQd)
  have hbd : d = baseBranch H0 E (1 / 𝔪) m.im ν p := hdat
  have hst : BranchState' H0 E (1 / 𝔪) m.im a (4 / 3) 𝔟 ν U p := by
    refine ⟨hRS, hγ, hY, h𝔟, hbranch, hpU, ?_, ?_⟩
    · rw [← hbd]; exact hinv
    · rw [← hbd]; exact hPS
  -- the size `ε = J₀/K` of the node
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hm0.le
  have hb0 : 0 ≤ 𝔟 ^ (-(dExp / 12)) := Real.rpow_nonneg (by linarith) _
  have hε1 : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [div_le_iff₀ hm0]
    have := hO'.2.2.2.2.2.1.trans hO'.2.2.2.2.2.2.1
    linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  have hθ : (d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m ≤ 2 * 𝔟 ^ (-(dExp / 18)) := by
    have h1 : (d.J 0 / d.m) ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 18)) := by
      calc (d.J 0 / d.m) ^ (2 / 3 : ℝ) ≤ (𝔟 ^ (-(dExp / 12))) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hε0 hε1 (by norm_num)
        _ = 𝔟 ^ (-(dExp / 18)) := by
            rw [← Real.rpow_mul (by linarith)]
            congr 1
            ring
    have h2 : 𝔟 ^ (-(dExp / 12)) ≤ 𝔟 ^ (-(dExp / 18)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟.le (by linarith)
    linarith
  have hCθ : Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) ≤
      Can * (2 * 𝔟 ^ (-(dExp / 18))) := mul_le_mul_of_nonneg_left hθ hCan0.le
  have hCθ0 : 0 ≤ Can * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) :=
    mul_nonneg hCan0.le (add_nonneg (Real.rpow_nonneg hε0 _) hε0)
  have hβ : 0 < remVar (1 / 𝔪) (gridTime g i) := mul_pos hγ (Real.exp_pos _)
  have hv := (stb_stepVar g hγ.le i).2
  have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hUo : IsOpen U := hbranch.1
  have hY' : 0 < m.im := hY
  intro X hX
  simp only [smObs, List.mem_cons, List.not_mem_nil, or_false] at hX
  -- the observable along the branch
  obtain ⟨Xq, hXq, hfun, hcap⟩ : ∃ Xq : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ,
      (Xq = (fun p' => analyticQ (baseBranch H0 E (1 / 𝔪) m.im ν p').G
          (baseBranch H0 E (1 / 𝔪) m.im ν p').β) ∨
        Xq = fun p' => pNat (baseBranch H0 E (1 / 𝔪) m.im ν p')) ∧
      (∀ Z, stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z = Xq (Z, p.2)) ∧
      ∀ a b : Site l, branchStep_cap U (fun q => Xq q a b)
        (128 * ((Cd + 16) * V ^ (A + 2)) ^ 3) := by
    rcases hX with rfl | rfl
    · refine ⟨_, Or.inl rfl, fun Z => by simp only [stageObsFn, hloc Z]; rfl, fun a b => ?_⟩
      have h1 := be_obs_Q hP hY a b
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hV0 : 0 ≤ V := (by positivity : (0 : ℝ) ≤ (l : ℝ) ^ 2).trans hV
      have hT0 : 0 ≤ ((Cd + 16) * V ^ (A + 2)) ^ 3 := by positivity
      exact ⟨by positivity, h1.2.1, fun q hq r hr => (h1.2.2 q hq r hr).trans (by linarith)⟩
    · refine ⟨_, Or.inr rfl, fun Z => by simp only [stageObsFn, hloc Z]; rfl, fun a b => ?_⟩
      exact be_obs_pNat hP hY a b
  have hAn := hCan l H0 E (1 / 𝔪) m.im 𝔟 ν U p hst Xq hXq
  rw [← hbd] at hAn
  have hnoise : ∀ y, noiseM (1 / 𝔪) Xq p y =
      ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) •
        stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y := by
    intro y
    ext a b
    simp only [noiseM, noiseCoef, stepTestBound_D, of_apply, Matrix.smul_apply, smul_eq_mul]
    have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a b) = fun Z => Xq (Z, p.2) a b :=
      funext fun Z => by rw [hfun Z]
    rw [e]
  refine ⟨fun w => ⟨?_, ?_⟩, fun a a' y y' => ?_⟩
  · refine (stb_br _ hβ hv hΔs hCθ0 ?_ w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCθ hΔs) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simp only [← hnoise]
    exact hAn.2.1
  · refine (stb_br' _ hβ hv hΔs hCθ0 ?_ w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCθ hΔs) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    simp only [← hnoise]
    exact hAn.2.2
  · have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i Z a a') =
        fun Z => (fun q => Xq q a a') (Z, p.2) := funext fun Z => by rw [hfun Z]
    simp only [stageHess, of_apply, e]
    exact (stb_quad_le hUo (hcap a a').2.1 hpU y y').trans ((hcap a a').2.2 p hpU 2 (by norm_num))

end SmNode

section SmFail

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The smoothing tests of stage `j` fail with conditional probability at most the sum of the
draw rate, the primitive rates of `Q`, `𝒫^♮` at `σ² = 2C𝔟^{−d/18}T₀` and the chaos rates at
`σ₂² = γ·mesh·γ·(l²)²(128T³)²`, under the hypotheses of the node lemma at `V = l²`, the size
bounds `PolySize` at the nodes and a stage of length at most `T₀`. -/
theorem stb_sm_fail {Cd A Can a : ℝ} (hCd : 0 < Cd) (hA : 0 ≤ A)
    (hbr : stepTestBound_Branch Cd A)
    (hCan : stepTestBound_Analytic Can a) (hCan0 : 0 < Can)
    (E 𝔪 𝔟 aρ CP Bs C ϑ T₀ : ℝ) (m : ℂ) (g : GridNodes n)
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (j : ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV' : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i)
    (h𝔪 : 0 < 𝔪) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ (l : ℝ) ^ 2)
    (hβV : ∀ i, k j ≤ i → i < k (j + 1) → (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ (l : ℝ) ^ 2)
    (hρle : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ))
    (hPS : ∀ ω i, k j ≤ i → i < k (j + 1) →
      stageOrd E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) CP Bs C ϑ m g c k ω i →
      PolySize (stageData E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g c k ω i) 𝔟 a)
    (hT0 : 0 < T₀) (hTj : gridTime g (k (j + 1)) - gridTime g (k j) ≤ T₀) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      (smTests E 𝔪 𝔟 aρ CP Bs C ϑ m g k c j)ᶜ
      ((2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
          Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2)) +
        2 * (2 * Fintype.card (Site l) * Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 /
          (8 * (Can * (2 * 𝔟 ^ (-(dExp / 18))) * T₀)))) +
        2 * (Fintype.card (Site l) ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) *
          Fintype.card (Site l) ^ 2 * (128 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 3) ^ 2) /
            (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2))) := by
  set ρ := ((l : ℝ) ^ 2) ^ (-aρ) with hρdef
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  have hreg := stepTestProb_reg E 𝔪 𝔟 aρ CP Bs C ϑ ((l : ℝ) ^ 2) m g c k j hk h𝔪 hY h𝔟 hQ hδ hVm
    le_rfl hβV hρle
  have hsub : ∀ X ∈ smObs (l := l), X ∈ scObs (l := l) := by
    intro X hX
    simp only [smObs, scObs, List.mem_cons, List.not_mem_nil, or_false] at hX ⊢
    tauto
  have hnode : ∀ ω i, k j ≤ i →
      i < k j + stageStop (stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω) k j →
      i < k (j + 1) ∧ stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i := by
    intro ω i h1 h2
    have hlt : i - k j < stageStop (stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω) k j := by omega
    have hord := stepTestProb_stop_ok _ k j hlt
    rw [Nat.add_sub_cancel' h1] at hord
    have := stepTestProb_stop_le (stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω) k j
    have := hk (Nat.lt_add_one j)
    exact ⟨by omega, hord⟩
  have hsm := fun ω i (h1 : k j ≤ i)
      (h2 : i < k j + stageStop (stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω) k j) =>
    stb_sm_node hCd hA hbr hCan hCan0 E 𝔪 𝔟 ρ CP Bs C ϑ ((l : ℝ) ^ 2) m g c k ω j i hk h𝔪 hY
      h𝔟 h1 (hnode ω i h1 h2).1 (hnode ω i h1 h2).2 hQ hδ hVm le_rfl
      (hβV i h1 (hnode ω i h1 h2).1) hρ hρle (hPS ω i h1 (hnode ω i h1 h2).1 (hnode ω i h1 h2).2)
  have hθ : 0 < Can * (2 * 𝔟 ^ (-(dExp / 18))) :=
    mul_pos hCan0 (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) _))
  have h := stb_stageFail P E 𝔪 𝔟 ρ m g c k hk hΦ hV' hY.ne' h𝔪
    (stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k)
    (fun i => stepTestProb_stageOrd_measurable E 𝔪 𝔟 ρ CP Bs C ϑ m g c k hk.monotone hΦ hV' i)
    smObs smObs stepTestProb_smObs_borel stepTestProb_smObs_borel
    (tol := 𝔟 ^ (-(dExp / 100))) (tolχ := ((l : ℝ) ^ 2) ^ (-(4 : ℝ)))
    (θ := Can * (2 * 𝔟 ^ (-(dExp / 18)))) (T := T₀)
    (K := 128 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 3) (M := 1 / 𝔪 * g.mesh) j
    (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (by positivity) _) hθ hT0 hTj
    (fun i => stb_stepVar_mesh g hγ.le i)
    (fun X hX ω i h1 h2 a b => (hreg X (hsub X hX) ω i h1 h2 a b).differentiableAt (by norm_num))
    (fun X hX ω i h1 h2 a b => hreg X (hsub X hX) ω i h1 h2 a b)
    (fun X hX ω i h1 h2 w => ((hsm ω i h1 h2) X hX).1 w)
    (fun X hX ω i h1 h2 a a' y y' => ((hsm ω i h1 h2) X hX).2 a a' y y')
  have hlen : (smObs (l := l)).length = 2 := rfl
  rw [hlen] at h
  refine stb_jfb_mono (fun ω hω => ?_) (stb_jfb_le (le_of_eq ?_) h)
  · exact hω
  · push_cast
    ring

end SmFail

/-! ### Numerical facts for the reduction -/

/-- The free root `m` at `|E| ≤ 𝔪^{−a_E}`, `l ≥ 𝔪⁴`: `1/8 ≤ Y ≤ 𝔪`, `Y ≥ min(a_E, 1) log 𝔪/16` and
`|Re m| ≤ 1/2` (Lemma 2 [fr:root] with (12.1) [fr:exp], `Y = Im m`). -/
theorem stb_env (aE : ℝ) (haE : 0 < aE) : ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ,
    FreeRoot l E (1 / 𝔪) m →
    1 / 8 ≤ m.im ∧ m.im ≤ 𝔪 ∧ min aE 1 * Real.log 𝔪 / 16 ≤ m.im ∧ |m.re| ≤ 1 / 2 := by
  obtain ⟨𝔪₁, h₁⟩ := freeRoot_central aE haE (1 / 2) (by norm_num)
  refine ⟨max 𝔪₁ 1, le_max_right _ _, fun 𝔪 h𝔪 l _ hl E hE m hm => ?_⟩
  have h𝔪1 : 1 ≤ 𝔪 := (le_max_right _ _).trans h𝔪
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hC := (h₁ 𝔪 ((le_max_left _ _).trans h𝔪) l hl E hE).2 m hm
  have hc := hC.2.1
  have hre := hC.2.2.1
  set h := freeHeight E (1 / 𝔪) with hh
  set a' := min aE 1 with ha'
  have ha'0 : 0 < a' := lt_min haE one_pos
  have hpos : 0 < |E| + 1 / 𝔪 := by positivity
  have hup : h ≤ Real.log 16 + Real.log 𝔪 := by
    rw [hh, freeHeight, ← Real.log_mul (by norm_num) h𝔪0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hpos]
    have : 1 ≤ 𝔪 * (|E| + 1 / 𝔪) := by
      rw [mul_add, mul_one_div_cancel h𝔪0.ne']
      nlinarith [abs_nonneg E]
    nlinarith
  have hlow : Real.log 8 + a' * Real.log 𝔪 ≤ h := by
    have e1 : |E| ≤ 𝔪 ^ (-a') :=
      hE.trans (Real.rpow_le_rpow_of_exponent_le h𝔪1 (neg_le_neg (min_le_left _ _)))
    have e2 : 1 / 𝔪 ≤ 𝔪 ^ (-a') := by
      rw [Real.rpow_neg h𝔪0.le, one_div]
      apply inv_anti₀ (Real.rpow_pos_of_pos h𝔪0 _)
      calc 𝔪 ^ a' ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (min_le_right _ _)
        _ = 𝔪 := Real.rpow_one 𝔪
    have hp : 0 < 𝔪 ^ a' := Real.rpow_pos_of_pos h𝔪0 _
    have e3 : 8 * 𝔪 ^ a' ≤ 16 / (|E| + 1 / 𝔪) := by
      rw [le_div_iff₀ hpos]
      have : 𝔪 ^ a' * 𝔪 ^ (-a') = 1 := by
        rw [← Real.rpow_add h𝔪0, add_neg_cancel, Real.rpow_zero]
      nlinarith
    rw [hh, freeHeight]
    calc Real.log 8 + a' * Real.log 𝔪 = Real.log (8 * 𝔪 ^ a') := by
          rw [Real.log_mul (by norm_num) hp.ne', Real.log_rpow h𝔪0]
      _ ≤ _ := Real.log_le_log (by positivity) e3
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have hl16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlm : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hlm' : Real.log 𝔪 ≤ 𝔪 - 1 := Real.log_le_sub_one_of_pos h𝔪0
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hh0 : 0 ≤ h := by nlinarith
  rw [abs_le] at hc
  have hY1 : (a' * Real.log 𝔪 + Real.log 8) / (4 * Real.pi) ≤ m.im := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hY2 : m.im ≤ 3 * (Real.log 16 + Real.log 𝔪) / (4 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hpiY : 0 < 4 * Real.pi := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hY1
    rw [le_div_iff₀ hpiY]
    nlinarith [mul_nonneg ha'0.le hlm]
  · refine hY2.trans ?_
    rw [div_le_iff₀ hpiY]
    nlinarith
  · refine le_trans ?_ hY1
    rw [le_div_iff₀ hpiY]
    have h1 : 0 ≤ a' * Real.log 𝔪 := mul_nonneg ha'0.le hlm
    nlinarith
  · have e : ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).re - E = 1 / 𝔪 * m.re := by
      simp [Complex.add_re, Complex.mul_re]
    rw [e, abs_mul, abs_of_pos (one_div_pos.2 h𝔪0)] at hre
    have h2 : 𝔪 * (1 / 𝔪 * |m.re|) ≤ 𝔪 * (1 / 𝔪 / 2) :=
      mul_le_mul_of_nonneg_left hre h𝔪0.le
    have e1 : 𝔪 * (1 / 𝔪 * |m.re|) = |m.re| := by field_simp
    have e2 : 𝔪 * (1 / 𝔪 / 2) = 1 / 2 := by field_simp
    linarith

/-- `log x ≤ x^ε/ε`, in the form `K₀ + K₁ log x ≤ x^e/K₂` for large `x`. -/
theorem stb_log_large {K0 K1 K2 e : ℝ} (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 < K2)
    (he : 0 < e) : ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → K0 + K1 * Real.log x ≤ x ^ e / K2 := by
  set c := K2 * (K0 + K1 / (e / 2)) with hc
  refine ⟨(max 1 c) ^ (2 / e), Real.one_le_rpow (le_max_left _ _) (by positivity),
    fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (Real.one_le_rpow (le_max_left _ _) (by positivity)).trans hx
  have hx0 : 0 < x := by linarith
  set t := x ^ (e / 2) with ht
  have ht1 : max 1 c ≤ t := by
    calc max 1 c = ((max 1 c) ^ (2 / e)) ^ (e / 2) := by
          rw [← Real.rpow_mul (by positivity)]
          field_simp
          simp
      _ ≤ t := Real.rpow_le_rpow (by positivity) hx (by positivity)
  have hlog : Real.log x ≤ t / (e / 2) := Real.log_le_rpow_div hx0.le (by positivity)
  have hxe : x ^ e = t * t := by
    rw [ht, ← Real.rpow_add hx0]
    ring_nf
  have ht0 : 1 ≤ t := (le_max_left _ _).trans ht1
  have htc : c ≤ t := (le_max_right _ _).trans ht1
  rw [hxe, le_div_iff₀ hK2]
  calc (K0 + K1 * Real.log x) * K2 ≤ (K0 + K1 * (t / (e / 2))) * K2 := by gcongr
    _ ≤ (K0 * t + K1 / (e / 2) * t) * K2 := by
        have : K0 ≤ K0 * t := le_mul_of_one_le_right hK0 ht0
        have e1 : K1 * (t / (e / 2)) = K1 / (e / 2) * t := by ring
        rw [e1]
        gcongr
    _ = c * t := by rw [hc]; ring
    _ ≤ t * t := mul_le_mul_of_nonneg_right htc (by linarith)

/-- `e^{−v^{−1/6}/2} ≤ 12!·2¹²·v²` for `v > 0`. -/
theorem stb_draw_le {v : ℝ} (hv : 0 < v) :
    Real.exp (-(v ^ (-(1 / 6 : ℝ))) / 2) ≤ (Nat.factorial 12 * 2 ^ 12 : ℝ) * v ^ 2 := by
  set x := v ^ (-(1 / 6 : ℝ)) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hv _
  have h1 : (x / 2) ^ 12 / (Nat.factorial 12) ≤ Real.exp (x / 2) :=
    Real.pow_div_factorial_le_exp (x := x / 2) (by positivity) 12
  have hx12 : x ^ 12 * v ^ 2 = 1 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hv.le, ← Real.rpow_natCast v 2,
      ← Real.rpow_add hv]
    norm_num
  have hf : (0 : ℝ) < Nat.factorial 12 := by positivity
  rw [neg_div, Real.exp_neg]
  rw [div_le_iff₀ hf] at h1
  have hE := Real.exp_pos (x / 2)
  rw [inv_le_iff_one_le_mul₀' hE]
  calc (1 : ℝ) = (x / 2) ^ 12 * (2 ^ 12 * v ^ 2) := by
        rw [div_pow]
        field_simp
        linarith [hx12]
    _ ≤ (Real.exp (x / 2) * Nat.factorial 12) * (2 ^ 12 * v ^ 2) := by gcongr
    _ = Real.exp (x / 2) * ((Nat.factorial 12 * 2 ^ 12 : ℝ) * v ^ 2) := by ring

/-- `|Site l| = l²`. -/
theorem stb_card : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
  simp [Fintype.card_prod, ZMod.card, sq]

/-- The draw rate of a stage: `∑ e^{−v_i^{−1/6}/2} ≤ 12!·2¹²·γ²·mesh` over the nodes `i < n`. -/
theorem stb_draw_sum {n : ℕ} (g : GridNodes n) {γ : ℝ} (hγ : 0 < γ) (a b : ℕ) :
    ∑ i ∈ Finset.Ico a (min b n), Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤
      (Nat.factorial 12 * 2 ^ 12 : ℝ) * (γ * g.mesh) * γ := by
  have hpos : ∀ i ∈ Finset.Ico a (min b n), 0 < g.stepVarN γ i := fun i hi =>
    stb_stepVar_pos g hγ ((Finset.mem_Ico.1 hi).2.trans_le (min_le_right _ _))
  calc ∑ i ∈ Finset.Ico a (min b n), Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤
      ∑ i ∈ Finset.Ico a (min b n), (Nat.factorial 12 * 2 ^ 12 : ℝ) *
        ((γ * g.mesh) * g.stepVarN γ i) := by
        refine Finset.sum_le_sum fun i hi => (stb_draw_le (hpos i hi)).trans ?_
        rw [sq]
        gcongr
        · exact (hpos i hi).le
        · exact stb_stepVar_mesh g hγ.le i
    _ = (Nat.factorial 12 * 2 ^ 12 : ℝ) * (γ * g.mesh) *
        ∑ i ∈ Finset.Ico a (min b n), g.stepVarN γ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        have hm : 0 ≤ γ * g.mesh :=
          (stb_stepVar g hγ.le 0).1.trans (stb_stepVar_mesh g hγ.le 0)
        gcongr
        exact stb_sum_stepVar g hγ.le _ _

/-- The size bound `PolySize` at `a = A_b(2B₀ + 64)` of a base state with `K = 𝔪/Y`,
`β = Y²γe^{−s}`, `y ∈ [1/2, 3/2]`, `1/8 ≤ Y ≤ 𝔪`, `0 ≤ s ≤ 60 log 𝔪`, `l ≤ 𝔪^{B₀+1}` and
`𝔪 ≤ 𝔟^{A_b}`. -/
theorem stb_poly (d : RespData l) {𝔪 𝔟 Y s Ab B₀ : ℝ} (hm : d.m = 1 / (1 / 𝔪 * Y))
    (hβ : d.β = Y ^ 2 * remVar (1 / 𝔪) s) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2)
    (hY : 1 / 8 ≤ Y) (hYm : Y ≤ 𝔪) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪)
    (h𝔪 : 2048 ≤ 𝔪) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (h𝔪b : 𝔪 ≤ 𝔟 ^ Ab) (h𝔟 : 1 ≤ 𝔟)
    (hB₀ : 0 ≤ B₀) : PolySize d 𝔟 (Ab * (2 * B₀ + 64)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := by linarith
  set a := Ab * (2 * B₀ + 64) with ha
  have hkey : ∀ q : ℝ, 0 ≤ q → 𝔪 ^ q ≤ 𝔟 ^ (Ab * q) := fun q hq => by
    rw [Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪b hq
  have hU : 𝔪 ^ (64 : ℕ) ≤ 𝔟 ^ a := by
    rw [← Real.rpow_natCast]
    refine le_trans ?_ (hkey (2 * B₀ + 64) (by linarith))
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  have hU0 : 0 < 𝔪 ^ (64 : ℕ) := by positivity
  have hUi : 𝔟 ^ (-a) ≤ (𝔪 ^ (64 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_anti₀ hU0 hU
  have hm2 : 𝔪 ^ 2 ≤ 𝔪 ^ (64 : ℕ) := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hdm : d.m = 𝔪 / Y := by rw [hm]; field_simp
  refine ⟨?_, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [stb_card]
    have h1 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
      calc (l : ℝ) ^ 2 ≤ (𝔪 ^ (B₀ + 1)) ^ 2 := by gcongr
        _ = 𝔪 ^ (2 * B₀ + 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
            push_cast
            ring_nf
    refine h1.trans ((Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith : 2 * B₀ + 2 ≤
      2 * B₀ + 64)).trans (hkey _ (by linarith)))
  · -- lower bound of the mass
    refine hUi.trans ?_
    have hes : (𝔪 ^ (60 : ℕ))⁻¹ ≤ Real.exp (-s) := by
      rw [Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos _) ?_
      calc Real.exp s ≤ Real.exp (60 * Real.log 𝔪) := Real.exp_le_exp.2 hs
        _ = 𝔪 ^ (60 : ℕ) := by
            rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
              Real.exp_log (by positivity)]
    obtain ⟨hy1, -⟩ := hy x
    have hmass : d.mass x = Y ^ 3 * Real.exp (-s) * d.y x ^ 2 / 𝔪 ^ 2 := by
      simp only [RespData.mass, RespData.h, hβ, hdm, remVar]
      field_simp
    rw [hmass, le_div_iff₀ (by positivity)]
    have hY3 : (1 / 8 : ℝ) ^ 3 ≤ Y ^ 3 := by gcongr
    have hy2 : (1 / 2 : ℝ) ^ 2 ≤ d.y x ^ 2 := by gcongr
    have e60 : 𝔪 ^ (64 : ℕ) = 𝔪 ^ (60 : ℕ) * 𝔪 ^ 2 * 𝔪 ^ 2 := by ring
    have h60 : 0 < 𝔪 ^ (60 : ℕ) := by positivity
    have hsq : (2048 : ℝ) ≤ 𝔪 ^ 2 := by nlinarith
    rw [e60, mul_inv, mul_inv]
    calc (𝔪 ^ (60 : ℕ))⁻¹ * (𝔪 ^ 2)⁻¹ * (𝔪 ^ 2)⁻¹ * 𝔪 ^ 2 =
        (𝔪 ^ (60 : ℕ))⁻¹ * (𝔪 ^ 2)⁻¹ := by field_simp
      _ ≤ (𝔪 ^ (60 : ℕ))⁻¹ * (1 / 2048) := by
          gcongr
          rw [one_div]
          exact inv_anti₀ (by norm_num) hsq
      _ = (1 / 8) ^ 3 * (𝔪 ^ (60 : ℕ))⁻¹ * (1 / 2) ^ 2 := by ring
      _ ≤ Y ^ 3 * Real.exp (-s) * d.y x ^ 2 := by gcongr
  · -- upper bound of the mass
    refine le_trans ?_ hU
    obtain ⟨-, hy2⟩ := hy x
    have hy0 : 0 ≤ d.y x := by linarith [(hy x).1]
    have hmass : d.mass x = Y ^ 3 * Real.exp (-s) * d.y x ^ 2 / 𝔪 ^ 2 := by
      simp only [RespData.mass, RespData.h, hβ, hdm, remVar]
      field_simp
    rw [hmass, div_le_iff₀ (by positivity)]
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc Y ^ 3 * Real.exp (-s) * d.y x ^ 2 ≤ 𝔪 ^ 3 * 1 * (3 / 2) ^ 2 := by gcongr
      _ ≤ 𝔪 ^ 2 * 𝔪 ^ 2 := by nlinarith [pow_pos h𝔪0 3]
      _ ≤ 𝔪 ^ (64 : ℕ) * 𝔪 ^ 2 := by gcongr
  · refine hUi.trans ?_
    rw [hdm, le_div_iff₀ hY0]
    have : (𝔪 ^ (64 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h𝔪1)
    nlinarith
  · refine le_trans ?_ hU
    rw [hdm, div_le_iff₀ hY0]
    nlinarith

omit [NeZero l] in
/-- `l² ≤ 𝔪^{2B₀+2}` from `l ≤ 𝔪^{B₀+1}`. -/
theorem stb_l2_le {𝔪 B₀ : ℝ} (h𝔪 : 0 < 𝔪) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) :
    (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
  calc (l : ℝ) ^ 2 ≤ (𝔪 ^ (B₀ + 1)) ^ 2 := by gcongr
    _ = 𝔪 ^ (2 * B₀ + 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪.le]
        push_cast
        ring_nf

/-- The draw rate of a stage is at most `𝔪^{−D_*}/12` when `24·12!·2¹² ≤ 𝔪²`, `l² ≥ 𝔪`,
`mesh ≤ (l²)^{−A_g}` and `A_g ≥ 1 + D_*`. -/
theorem stb_rate_draw {n : ℕ} (g : GridNodes n) {𝔪 DS Ag : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hC : 24 * (Nat.factorial 12 * 2 ^ 12 : ℝ) ≤ 𝔪 ^ 2) (hV : 𝔪 ≤ (l : ℝ) ^ 2)
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag)) (hAg : 1 + DS ≤ Ag) (hDS : 0 ≤ DS) (a b : ℕ) :
    2 * Fintype.card (Site l) * ∑ i ∈ Finset.Ico a (min b n),
        Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 12 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  set V := (l : ℝ) ^ 2 with hVdef
  have hV1 : 1 ≤ V := h𝔪.trans hV
  have hV0 : 0 < V := by linarith
  set C12 := (Nat.factorial 12 * 2 ^ 12 : ℝ) with hC12
  have hC0 : 0 < C12 := by positivity
  have hs := stb_draw_sum g (one_div_pos.2 h𝔪0) a b
  rw [stb_card]
  have hVA : V * V ^ (-Ag) ≤ 𝔪 ^ (-DS) := by
    calc V * V ^ (-Ag) = V ^ (1 - Ag) := by
          rw [sub_eq_add_neg, Real.rpow_add hV0, Real.rpow_one]
      _ ≤ V ^ (-DS) := Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      _ ≤ 𝔪 ^ (-DS) := Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith)
  have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
    ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
  calc 2 * V * ∑ i ∈ Finset.Ico a (min b n),
        Real.exp (-(g.stepVarN (1 / 𝔪) i ^ (-(1 / 6 : ℝ))) / 2) ≤
      2 * V * (C12 * (1 / 𝔪 * g.mesh) * (1 / 𝔪)) := by gcongr
    _ = 2 * C12 * (1 / 𝔪 ^ 2) * (V * g.mesh) := by ring
    _ ≤ 2 * C12 * (1 / 𝔪 ^ 2) * (V * V ^ (-Ag)) := by gcongr
    _ ≤ 2 * C12 * (1 / 𝔪 ^ 2) * 𝔪 ^ (-DS) := by gcongr
    _ ≤ 𝔪 ^ (-DS) / 12 := by
        have h1 : 2 * C12 * (1 / 𝔪 ^ 2) ≤ 1 / 12 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
        nlinarith

/-- The primitive rate of the two smoothing families is at most `𝔪^{−D_*}/12` when
`log 48 + (2B₀ + 2 + D_*) log 𝔪 ≤ 𝔟^{32d/900}/(32C L₀)` and `l² ≤ 𝔪^{2B₀+2}`. -/
theorem stb_rate_prim {𝔪 𝔟 Can L₀ B₀ DS : ℝ} (h𝔪 : 1 ≤ 𝔪) (h𝔟 : 0 < 𝔟) (hCan : 0 < Can)
    (hL₀ : 0 < L₀) (hl : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2))
    (hlog : Real.log 48 + (2 * B₀ + 2 + DS) * Real.log 𝔪 ≤
      𝔟 ^ (dExp * 32 / 900) / (32 * Can * L₀)) :
    2 * (2 * Fintype.card (Site l) * Real.exp (-(𝔟 ^ (-(dExp / 100))) ^ 2 /
      (8 * (Can * (2 * 𝔟 ^ (-(dExp / 18))) * (2 * L₀))))) ≤ 𝔪 ^ (-DS) / 12 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  rw [stb_card]
  have he : (𝔟 ^ (-(dExp / 100))) ^ 2 / (8 * (Can * (2 * 𝔟 ^ (-(dExp / 18))) * (2 * L₀))) =
      𝔟 ^ (dExp * 32 / 900) / (32 * Can * L₀) := by
    have e1 : (𝔟 ^ (-(dExp / 100))) ^ 2 = 𝔟 ^ (dExp * 32 / 900) * 𝔟 ^ (-(dExp / 18)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, ← Real.rpow_add h𝔟]
      congr 1
      push_cast
      ring
    rw [e1]
    have : 0 < 𝔟 ^ (-(dExp / 18)) := Real.rpow_pos_of_pos h𝔟 _
    field_simp
    ring
  rw [neg_div, he]
  have hx : Real.exp (-(𝔟 ^ (dExp * 32 / 900) / (32 * Can * L₀))) ≤
      Real.exp (-(Real.log 48 + (2 * B₀ + 2 + DS) * Real.log 𝔪)) :=
    Real.exp_le_exp.2 (neg_le_neg hlog)
  have hE : Real.exp (-(Real.log 48 + (2 * B₀ + 2 + DS) * Real.log 𝔪)) =
      1 / (48 * (𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ DS)) := by
    rw [Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num), ← Real.rpow_add h𝔪0,
      Real.rpow_def_of_pos h𝔪0]
    rw [one_div]
    congr 2
    ring_nf
  rw [hE] at hx
  have hP : 0 < 𝔪 ^ (2 * B₀ + 2) := Real.rpow_pos_of_pos h𝔪0 _
  have hD : 0 < 𝔪 ^ DS := Real.rpow_pos_of_pos h𝔪0 _
  have hneg : 𝔪 ^ (-DS) = 1 / 𝔪 ^ DS := by rw [Real.rpow_neg h𝔪0.le, one_div]
  rw [hneg]
  calc 2 * (2 * (l : ℝ) ^ 2 * Real.exp (-(𝔟 ^ (dExp * 32 / 900) / (32 * Can * L₀)))) ≤
      2 * (2 * 𝔪 ^ (2 * B₀ + 2) * (1 / (48 * (𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ DS)))) := by
        gcongr
    _ = 1 / 𝔪 ^ DS / 12 := by field_simp; ring

/-- The chaos rate of the two smoothing families is at most `𝔪^{−D_*}/12` when
`12·16·128²(C_d + 16)⁶ ≤ 𝔪²`, `l² ≥ 𝔪`, `mesh ≤ (l²)^{−A_g}` and `A_g = 6A + 25 + D_*`. -/
theorem stb_rate_chaos {n : ℕ} (g : GridNodes n) {𝔪 DS Cd A : ℝ} (h𝔪 : 1 ≤ 𝔪)
    (hCd : 0 < Cd) (hDS : 0 ≤ DS)
    (hC : 12 * (16 * 128 ^ 2 * (Cd + 16) ^ 6) ≤ 𝔪 ^ 2) (hV : 𝔪 ≤ (l : ℝ) ^ 2)
    (hmesh : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-(6 * A + 25 + DS))) :
    2 * (Fintype.card (Site l) ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) *
      Fintype.card (Site l) ^ 2 * (128 * ((Cd + 16) * ((l : ℝ) ^ 2) ^ (A + 2)) ^ 3) ^ 2) /
        (((l : ℝ) ^ 2) ^ (-(4 : ℝ))) ^ 2)) ≤ 𝔪 ^ (-DS) / 12 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  set V := (l : ℝ) ^ 2 with hVdef
  have hV1 : 1 ≤ V := h𝔪.trans hV
  have hV0 : 0 < V := by linarith
  rw [stb_card]
  have hm0 : 0 ≤ g.mesh := (stb_stepVar g zero_le_one 0).1.trans
    ((stb_stepVar_mesh g zero_le_one 0).trans (by rw [one_mul]))
  have hpow : V ^ 2 * V ^ 2 * (V ^ (A + 2)) ^ 6 / (V ^ (-(4 : ℝ))) ^ 2 *
      V ^ (-(6 * A + 25 + DS)) = V ^ (-(1 + DS)) := by
    simp only [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]
    rw [div_eq_mul_inv, ← Real.rpow_neg hV0.le]
    simp only [← Real.rpow_add hV0]
    congr 1
    push_cast
    ring
  have hfin : V ^ (-(1 + DS)) ≤ 𝔪 ^ (-DS) :=
    (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith))
  set W := 16 * 128 ^ 2 * (Cd + 16) ^ 6 with hW
  have hlhs : 2 * (V ^ 2 * (8 * (1 / 𝔪 * g.mesh * (1 / 𝔪) * V ^ 2 *
      (128 * ((Cd + 16) * V ^ (A + 2)) ^ 3) ^ 2) / (V ^ (-(4 : ℝ))) ^ 2)) =
      W * (1 / 𝔪 ^ 2) * (g.mesh * (V ^ 2 * V ^ 2 * (V ^ (A + 2)) ^ 6 / (V ^ (-(4 : ℝ))) ^ 2)) := by
    rw [hW]
    ring
  rw [hlhs]
  have hX : 0 ≤ V ^ 2 * V ^ 2 * (V ^ (A + 2)) ^ 6 / (V ^ (-(4 : ℝ))) ^ 2 := by positivity
  calc W * (1 / 𝔪 ^ 2) * (g.mesh * (V ^ 2 * V ^ 2 * (V ^ (A + 2)) ^ 6 / (V ^ (-(4 : ℝ))) ^ 2)) ≤
      W * (1 / 𝔪 ^ 2) * (V ^ (-(6 * A + 25 + DS)) *
        (V ^ 2 * V ^ 2 * (V ^ (A + 2)) ^ 6 / (V ^ (-(4 : ℝ))) ^ 2)) := by gcongr
    _ = W * (1 / 𝔪 ^ 2) * V ^ (-(1 + DS)) := by rw [← hpow]; ring
    _ ≤ W * (1 / 𝔪 ^ 2) * 𝔪 ^ (-DS) := by gcongr
    _ ≤ 𝔪 ^ (-DS) / 12 := by
        have h1 : W * (1 / 𝔪 ^ 2) ≤ 1 / 12 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h2 : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
        nlinarith

/-! ### The reduction from the hypotheses of the statements -/

/-- The numerical hypotheses of the node lemma at `V = l²` for `𝔪 ≥ 𝔪₁`: `𝔟 > 1`,
`𝔟 ≥ 𝔪^{1/A_b}`, `𝔟^{−d/10⁴} ≤ 1/4`, `CY^{−0.15} + 𝔟^{−ϑ} ≤ 1/2`, `|m| + Y + 2/Y ≤ l²`,
`(l²)^{−a_ρ} ≤ (1000·4/3)⁻¹(l²)^{−18}`, `1/8 ≤ Y ≤ 𝔪` and `𝔪^{64} ≤ l² ≤ 𝔪^{2B₀+2}`. -/
theorem stb_frame (aE : ℝ) (haE : 0 < aE) (B₀ Ab aρ C ϑ : ℝ) (hAb : 1 ≤ Ab)
    (haρ : 19 ≤ aρ) (hC : 0 < C) (hϑ : 0 < ϑ) : ∃ 𝔪₁ : ℝ, 2048 ≤ 𝔪₁ ∧
    ∀ 𝔪 𝔟 : ℝ, 𝔪₁ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m →
    1 < 𝔟 ∧ 𝔪 ^ (1 / Ab) ≤ 𝔟 ∧ 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 ∧
      C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2 ∧ ‖m‖ + m.im + 2 / m.im ≤ (l : ℝ) ^ 2 ∧
      ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) ∧
      1 / 8 ≤ m.im ∧ m.im ≤ 𝔪 ∧ 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 ∧ (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := by
  obtain ⟨𝔪e, h𝔪e1, henv⟩ := stb_env aE haE
  set Bst : ℝ := max ((4 : ℝ) ^ ((10 : ℝ) ^ 14)) ((4 : ℝ) ^ (1 / ϑ)) with hBst
  set Yc : ℝ := (4 * C) ^ (1 / (0.15 : ℝ)) with hYc
  set a' := min aE 1 with ha'
  have ha'0 : 0 < a' := lt_min haE one_pos
  refine ⟨max (max 𝔪e 2048) (max (Bst ^ Ab) (Real.exp (16 * Yc / a'))),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔪b l _ hl32 hlB E hE m hm
  have h𝔪2 : 2048 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hl4 : 𝔪 ^ 4 ≤ (l : ℝ) := (pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32
  obtain ⟨hY8, hYm, hYlog, hre⟩ := henv 𝔪 (((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪)
    l hl4 E hE m hm
  have hY0 : 0 < m.im := by linarith
  have hAb0 : 0 < Ab := by linarith
  -- `𝔟 ≥ 𝔪^{1/A_b} ≥ B_*`
  have hb1 : 𝔪 ^ (1 / Ab) ≤ 𝔟 := by
    calc 𝔪 ^ (1 / Ab) ≤ (𝔟 ^ Ab) ^ (1 / Ab) := Real.rpow_le_rpow h𝔪0.le h𝔪b (by positivity)
      _ = 𝔟 := by rw [← Real.rpow_mul h𝔟0.le, mul_one_div_cancel hAb0.ne', Real.rpow_one]
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ ((10 : ℝ) ^ 14) := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ 4 ^ ((10 : ℝ) ^ 14) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hBst4 : 4 ≤ Bst := h4.trans (le_max_left _ _)
  have hBb : Bst ≤ 𝔟 := by
    calc Bst = (Bst ^ Ab) ^ (1 / Ab) := by
          rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hAb0.ne', Real.rpow_one]
      _ ≤ 𝔪 ^ (1 / Ab) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _)
          (((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪) (by positivity)
      _ ≤ 𝔟 := hb1
  have h𝔟4 : 4 ≤ 𝔟 := hBst4.trans hBb
  have hdE : 0 < dExp := by norm_num [dExp]
  -- `𝔟^{−d/10⁴} ≤ 1/4`
  have hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 := by
    calc 𝔟 ^ (-(dExp / 10000)) ≤ ((4 : ℝ) ^ ((10 : ℝ) ^ 14)) ^ (-(dExp / 10000)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) ((le_max_left _ _).trans hBb)
            (by linarith)
      _ = 1 / 4 := by
          rw [← Real.rpow_mul (by norm_num)]
          norm_num [dExp]
  -- `δ ≤ 1/2`
  have hYc0 : 0 < Yc := Real.rpow_pos_of_pos (by positivity) _
  have hYY : Yc ≤ m.im := by
    have hlog : 16 * Yc / a' ≤ Real.log 𝔪 := by
      rw [← Real.log_exp (16 * Yc / a')]
      exact Real.log_le_log (Real.exp_pos _)
        (((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪)
    have : Yc ≤ a' * Real.log 𝔪 / 16 := by
      rw [div_le_iff₀ ha'0] at hlog
      linarith
    linarith
  have hδ1 : C * m.im ^ (-(0.15 : ℝ)) ≤ 1 / 4 := by
    have h1 : m.im ^ (-(0.15 : ℝ)) ≤ Yc ^ (-(0.15 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hYc0 hYY (by norm_num)
    have h2 : Yc ^ (-(0.15 : ℝ)) = (4 * C)⁻¹ := by
      rw [hYc, ← Real.rpow_mul (by positivity),
        show 1 / (0.15 : ℝ) * -0.15 = -1 by norm_num, Real.rpow_neg_one]
    rw [h2] at h1
    calc C * m.im ^ (-(0.15 : ℝ)) ≤ C * (4 * C)⁻¹ := mul_le_mul_of_nonneg_left h1 hC.le
      _ = 1 / 4 := by field_simp
  have hδ2 : 𝔟 ^ (-ϑ) ≤ 1 / 4 := by
    calc 𝔟 ^ (-ϑ) ≤ ((4 : ℝ) ^ (1 / ϑ)) ^ (-ϑ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) ((le_max_right _ _).trans hBb)
            (by linarith)
      _ = 1 / 4 := by
          rw [← Real.rpow_mul (by norm_num)]
          field_simp
          norm_num
  -- `V = l²`
  have hV64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = (𝔪 ^ 32) ^ 2 := by ring
      _ ≤ (l : ℝ) ^ 2 := by gcongr
  have hm2 : 𝔪 ^ 2 ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hVm : ‖m‖ + m.im + 2 / m.im ≤ (l : ℝ) ^ 2 := by
    have h1 : ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY0] at h1
    have h2 : 2 / m.im ≤ 16 := by
      rw [div_le_iff₀ hY0]
      linarith
    nlinarith
  have hV1 : 2048 ≤ (l : ℝ) ^ 2 := by nlinarith
  have hρle : ((l : ℝ) ^ 2) ^ (-aρ) ≤ 1 / (1000 * (4 / 3)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) := by
    set V := (l : ℝ) ^ 2
    have hV0 : 0 < V := by linarith
    calc V ^ (-aρ) ≤ V ^ (-19 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith)
      _ = V ^ (-18 : ℝ) * V⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hV0]
          norm_num
      _ ≤ V ^ (-18 : ℝ) * (1 / (1000 * (4 / 3))) := by
          gcongr
          rw [inv_le_comm₀ hV0 (by norm_num)]
          norm_num
          linarith
      _ = 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := by ring
  exact ⟨by linarith, hb1, hQ, by linarith, hVm, hρle, hY8, hYm, hV64, stb_l2_le h𝔪0 hlB⟩

section Stage

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

omit [NeZero l] in
/-- In a stage `j < N` of a division of `[d log 𝔟, 60 log 𝔪]` (`𝔟 ≥ 1`), the node times lie in
`[0, 60 log 𝔪]`, the stage has length at most `2L₀` and `β_i⁻¹ ≤ 𝔪^{61} ≤ l²` when
`𝔪 ≥ 1`, `𝔪^{64} ≤ l²`. -/
theorem stb_stage (g : GridNodes n) {L₀ 𝔪 𝔟 : ℝ} {N : ℕ} {k : ℕ → ℕ}
    (hdiv : IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k) {j : ℕ} (hj : j < N)
    (h𝔟 : 1 ≤ 𝔟) (h𝔪 : 1 ≤ 𝔪) (hV : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2) :
    (∀ i, k j ≤ i → i < k (j + 1) → 0 ≤ gridTime g i ∧ gridTime g i ≤ 60 * Real.log 𝔪 ∧
      (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ (l : ℝ) ^ 2) ∧
    gridTime g (k (j + 1)) - gridTime g (k j) ≤ 2 * L₀ := by
  obtain ⟨hk, -, h0, hN, hlen⟩ := hdiv
  have h𝔪0 : 0 < 𝔪 := by linarith
  refine ⟨fun i h1 h2 => ?_, (hlen j hj).2⟩
  have hs0 : 0 ≤ gridTime g i := by
    have := stb_time_mono g ((hk.monotone (Nat.zero_le j)).trans h1)
    rw [h0] at this
    have : 0 ≤ dExp * Real.log 𝔟 :=
      mul_nonneg (by norm_num [dExp]) (Real.log_nonneg h𝔟)
    linarith
  have hs : gridTime g i ≤ 60 * Real.log 𝔪 := by
    have := stb_time_mono g (h2.le.trans (hk.monotone (Nat.succ_le_of_lt hj)))
    rw [hN] at this
    exact this
  refine ⟨hs0, hs, ?_⟩
  have he : Real.exp (gridTime g i) ≤ 𝔪 ^ 60 := by
    calc Real.exp (gridTime g i) ≤ Real.exp (60 * Real.log 𝔪) := Real.exp_le_exp.2 hs
      _ = 𝔪 ^ 60 := by
          rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity)]
  have e : (remVar (1 / 𝔪) (gridTime g i))⁻¹ = 𝔪 * Real.exp (gridTime g i) := by
    simp only [remVar, Real.exp_neg]
    field_simp
  rw [e]
  calc 𝔪 * Real.exp (gridTime g i) ≤ 𝔪 * 𝔪 ^ 60 := by gcongr
    _ ≤ 𝔪 ^ 64 := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ h𝔪 (by norm_num)
    _ ≤ _ := hV

/-- At a node of stage `j` where the node condition holds, the frozen data has the size bound
`PolySize` at `a = A_b(2B₀ + 64)`, under the frame of `stb_frame` and `0 ≤ s_i ≤ 60 log 𝔪`. -/
theorem stb_node_poly (E 𝔪 𝔟 ρ CP Bs C ϑ Ab B₀ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hk : StrictMono k) (h𝔪 : 2048 ≤ 𝔪) (hY8 : 1 / 8 ≤ m.im) (hYm : m.im ≤ 𝔪)
    (h𝔟 : 1 < 𝔟) (hji : k j ≤ i) (hij : i < k (j + 1))
    (hord : stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ (l : ℝ) ^ 2) (hs0 : 0 ≤ gridTime g i)
    (hs : gridTime g i ≤ 60 * Real.log 𝔪) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1)) (h𝔪b : 𝔪 ≤ 𝔟 ^ Ab)
    (hB₀ : 0 ≤ B₀) :
    PolySize (stageData E 𝔪 𝔟 ρ m g c k ω i) 𝔟 (Ab * (2 * B₀ + 64)) := by
  have hY : 0 < m.im := by linarith
  obtain ⟨-, -, -, -, hdat⟩ := stepTestProb_node E 𝔪 𝔟 ρ CP Bs C ϑ ((l : ℝ) ^ 2) m g c k ω j i hk
    (by linarith) hY h𝔟 hji hij hord hQ hδ hVm
  set d := stageData E 𝔪 𝔟 ρ m g c k ω i with hd
  have hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := by
    intro x
    have h1 := hord.2.1 x
    have h2 : (m / (m.im : ℂ)).im = 1 := by
      rw [Complex.div_ofReal_im, div_self hY.ne']
    have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
    rw [Complex.sub_im, h2] at h3
    have := abs_le.1 (h3.trans (h1.trans hδ))
    change 1 / 2 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 3 / 2
    constructor <;> linarith [this.1, this.2]
  exact stb_poly d (by rw [hdat]; rfl) (by rw [hdat]; rfl) hy hY8 hYm hs0 hs h𝔪 hl h𝔪b h𝔟.le hB₀

end Stage

/-! ### Forms on the range of `Π₀` -/

section Forms

/-- `Π² = Π`, `Πᵀ = Π`, `Π₀Π = ΠΠ₀ = 0`, `Π₀² = Π₀` and `Π₀ᵀ = Π₀`. -/
theorem stb_proj :
    (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj ∧
      (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj ∧
      (offConst : Matrix (Site l) (Site l) ℝ) * constProj = 0 ∧
      (constProj : Matrix (Site l) (Site l) ℝ) * offConst = 0 ∧
      (offConst : Matrix (Site l) (Site l) ℝ) * offConst = offConst ∧
      (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
  have hN : (Fintype.card (Site l) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hPP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [constProj, of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hPT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by ext a b; rfl
  refine ⟨hPP, hPT, ?_, ?_, ?_, ?_⟩
  · rw [offConst, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  · rw [offConst, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  · rw [offConst, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP]
    abel
  · rw [offConst, transpose_sub, transpose_one, hPT]

/-- `ΠX = 0` for a symmetric `X` with `XΠ = 0`. -/
theorem stb_PX {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) : constProj * X = 0 := by
  have h := congrArg transpose hXP
  rwa [transpose_mul, stb_proj.2.1, hX, transpose_zero] at h

/-- `f·(SᵀMS f) = (Sf)·(M(Sf))`. -/
theorem stb_dot_conj (S M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((Sᵀ * M * S) *ᵥ f) = (S *ᵥ f) ⬝ᵥ (M *ᵥ (S *ᵥ f)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- `0 ≤ f·Π₀f ≤ f·f`. -/
theorem stb_off_form (f : Site l → ℝ) :
    0 ≤ f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f) ∧
      f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f) ≤ f ⬝ᵥ f := by
  have hP : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f =
      fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b := by
    ext a
    simp [constProj, mulVec, dotProduct, Finset.mul_sum]
  have h := stb_dot_conj offConst 1 f
  rw [stb_proj.2.2.2.2.2, Matrix.mul_one, stb_proj.2.2.2.2.1] at h
  rw [h]
  refine ⟨Finset.sum_nonneg fun _ _ => by rw [Matrix.one_mulVec]; exact mul_self_nonneg _, ?_⟩
  rw [← h, offConst, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hP]
  have e1 : f ⬝ᵥ (fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b) =
      (Fintype.card (Site l) : ℝ)⁻¹ * (∑ b, f b) ^ 2 := by
    simp only [dotProduct]
    rw [← Finset.sum_mul]
    ring
  rw [e1]
  have : 0 ≤ (Fintype.card (Site l) : ℝ)⁻¹ * (∑ b, f b) ^ 2 := by positivity
  linarith

/-- Scalar multiples of a form `A ≽ 0` are ordered as the scalars. -/
theorem stb_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := fun f => by
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hst h

/-- The inverse on the range of `Π₀` of a symmetric `X` killing constants with `X + Π`
invertible. -/
theorem stb_K {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) (hXP : X * constProj = 0)
    (hdet : IsUnit (X + constProj).det) :
    offConstInv X * constProj = 0 ∧ X * offConstInv X = offConst ∧
      offConstInv X * X = offConst ∧ (offConstInv X)ᵀ = offConstInv X := by
  obtain ⟨hPP, hPT, -⟩ := stb_proj (l := l)
  have hPX := stb_PX hX hXP
  set Y := (X + constProj)⁻¹ with hY
  have h1 : Y * (X + constProj) = 1 := nonsing_inv_mul _ hdet
  have h2 : (X + constProj) * Y = 1 := mul_nonsing_inv _ hdet
  have hYP : Y * constProj = constProj := by
    have e : (X + constProj) * constProj = constProj := by
      rw [Matrix.add_mul, hXP, zero_add, hPP]
    calc Y * constProj = Y * ((X + constProj) * constProj) := by rw [e]
      _ = constProj := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hPY : constProj * Y = constProj := by
    have e : constProj * (X + constProj) = constProj := by
      rw [Matrix.mul_add, hPX, zero_add, hPP]
    calc constProj * Y = (constProj * (X + constProj)) * Y := by rw [e]
      _ = constProj := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  have hXY : X * Y = 1 - constProj := by
    rw [Matrix.add_mul, hPY] at h2; rw [← h2]; abel
  have hYX : Y * X = 1 - constProj := by
    rw [Matrix.mul_add, hYP] at h1; rw [← h1]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [offConstInv, ← hY, Matrix.sub_mul, hYP, hPP, sub_self]
  · rw [offConstInv, ← hY, Matrix.mul_sub, hXY, hXP, sub_zero, offConst]
  · rw [offConstInv, ← hY, Matrix.sub_mul, hYX, hPX, sub_zero, offConst]
  · unfold offConstInv
    rw [transpose_sub, transpose_nonsing_inv, transpose_add, hX, hPT]

/-- `offConstInv X = Y` once `(X + Π)(Y + Π) = I`. -/
theorem stb_offInv_eq {X Y : Matrix (Site l) (Site l) ℝ}
    (h : (X + constProj) * (Y + constProj) = 1) : offConstInv X = Y := by
  rw [offConstInv, Matrix.inv_eq_right_inv h, add_sub_cancel_right]

/-- `offConstInv (tX) = t⁻¹ offConstInv X` and `offConstInv (offConstInv X) = X` for `t ≠ 0` and
a symmetric `X` killing constants with `X + Π` invertible. -/
theorem stb_offInv {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X)
    (hXP : X * constProj = 0) (hdet : IsUnit (X + constProj).det) {t : ℝ} (ht : t ≠ 0) :
    offConstInv (t • X) = t⁻¹ • offConstInv X ∧ IsUnit (t • X + constProj).det ∧
      offConstInv (offConstInv X) = X ∧ IsUnit (offConstInv X + constProj).det := by
  obtain ⟨hKP, hXK, hKX, -⟩ := stb_K hX hXP hdet
  obtain ⟨hPP, -⟩ := stb_proj (l := l)
  have hPX := stb_PX hX hXP
  have hPK : constProj * offConstInv X = 0 := by
    rw [offConstInv, Matrix.mul_sub, hPP]
    have e : constProj * (X + constProj) = constProj := by
      rw [Matrix.mul_add, hPX, zero_add, hPP]
    have h2 : (X + constProj) * (X + constProj)⁻¹ = 1 := mul_nonsing_inv _ hdet
    calc constProj * (X + constProj)⁻¹ - constProj =
        (constProj * (X + constProj)) * (X + constProj)⁻¹ - constProj := by rw [e]
      _ = 0 := by rw [Matrix.mul_assoc, h2, Matrix.mul_one, sub_self]
  have h1 : (t • X + constProj) * (t⁻¹ • offConstInv X + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, hXK, hXP, hPK, hPP, smul_smul, mul_inv_cancel₀ ht,
      one_smul, smul_zero, smul_zero, add_zero, zero_add, offConst, sub_add_cancel]
  have h2 : (offConstInv X + constProj) * (X + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hKX, hKP, hPX, hPP, add_zero, zero_add,
      offConst, sub_add_cancel]
  exact ⟨stb_offInv_eq h1, Matrix.isUnit_det_of_right_inverse h1, stb_offInv_eq h2,
    Matrix.isUnit_det_of_right_inverse h2⟩

/-- `offConstInv (tΠ₀) = t⁻¹Π₀` for `t ≠ 0`. -/
theorem stb_offInv_off {t : ℝ} (ht : t ≠ 0) :
    offConstInv (t • (offConst : Matrix (Site l) (Site l) ℝ)) = t⁻¹ • offConst := by
  obtain ⟨hPP, -, hOP, hPO, hOO, -⟩ := stb_proj (l := l)
  refine stb_offInv_eq ?_
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, hOO, hOP, hPO, hPP, smul_smul, mul_inv_cancel₀ ht,
    one_smul, smul_zero, smul_zero, add_zero, zero_add, offConst, sub_add_cancel]

/-- A symmetric `U` killing constants with `U ≼ tI` has `U ≼ tΠ₀`. -/
theorem stb_U_off {U : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U)
    (hUP : U * constProj = 0) {t : ℝ} (h : LoewnerLe U (t • 1)) :
    LoewnerLe U (t • (offConst : Matrix (Site l) (Site l) ℝ)) := fun f => by
  have hPU := stb_PX hUT hUP
  have e : offConstᵀ * U * offConst = U := by
    rw [stb_proj.2.2.2.2.2, offConst, Matrix.sub_mul, Matrix.one_mul, hPU, sub_zero,
      Matrix.mul_sub, Matrix.mul_one, hUP, sub_zero]
  have h1 := h (offConst *ᵥ f)
  have h2 := stb_dot_conj offConst 1 f
  rw [stb_proj.2.2.2.2.2, Matrix.mul_one, stb_proj.2.2.2.2.1, Matrix.one_mulVec] at h2
  rw [smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h1
  rw [← e, stb_dot_conj, smul_mulVec, dotProduct_smul, smul_eq_mul, h2]
  exact h1

/-- The comparison of `𝓛` with `𝓛̄ = U⁻¹` on the range of `Π₀`: from
`(1 − Δ)𝓛̄ ≼ 𝓛 ≼ (1 + Δ)𝓛̄`, `0 ≤ Δ ≤ 1/2` and `U ≼ tΠ₀`, `2t ≥ 1`, the gap
`𝓛 ≽ (2t)⁻¹Π₀`, `𝓛 + Π` invertible with inverse entries at most `2t`, and
`U/2 ≼ 𝒦 ≼ 2U`, `𝒦 = 𝓛⁻¹` on the range of `Π₀`. -/
theorem stb_Kd {U L : Matrix (Site l) (Site l) ℝ} (hUT : Uᵀ = U) (hU0 : LoewnerLe 0 U)
    (hUP : U * constProj = 0) (hUdet : IsUnit (U + constProj).det) (hLT : Lᵀ = L)
    (hLP : L * constProj = 0) {Δ t : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / 2) (ht : 1 ≤ 2 * t)
    (hUt : LoewnerLe U (t • offConst))
    (hlo : LoewnerLe ((1 - Δ) • offConstInv U) L) (hhi : LoewnerLe L ((1 + Δ) • offConstInv U)) :
    (∀ f : Site l → ℝ, (2 * t)⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) ≤
      f ⬝ᵥ (L *ᵥ f)) ∧ IsUnit (L + constProj).det ∧
      (∀ a b, |(L + (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ 2 * t) ∧
      LoewnerLe 0 (offConstInv L) ∧ LoewnerLe ((1 / 2 : ℝ) • U) (offConstInv L) ∧
      LoewnerLe (offConstInv L) ((2 : ℝ) • U) := by
  obtain ⟨-, -, hOP, -, -, hOT⟩ := stb_proj (l := l)
  have ht0 : 0 < t := by linarith
  obtain ⟨hBP, -, -, hBT⟩ := stb_K hUT hUP hUdet
  set B := offConstInv U with hBdef
  obtain ⟨-, -, hBB, hBdet⟩ := stb_offInv hUT hUP hUdet one_ne_zero
  have htT : (t • (offConst : Matrix (Site l) (Site l) ℝ))ᵀ = t • offConst := by
    rw [transpose_smul, hOT]
  have hlowB := loewner_offConstInv_anti hUT htT hU0 hUP (by rw [Matrix.smul_mul, hOP, smul_zero])
    hUdet hUt
  rw [stb_offInv_off ht0.ne'] at hlowB
  have hBf : ∀ f : Site l → ℝ, t⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) ≤
      f ⬝ᵥ (B *ᵥ f) := fun f => by
    have := hlowB f
    rwa [smul_mulVec, dotProduct_smul, smul_eq_mul] at this
  have hB0 : LoewnerLe 0 B := fun f => by
    rw [Matrix.zero_mulVec, dotProduct_zero]
    exact (mul_nonneg (inv_nonneg.2 ht0.le) (stb_off_form f).1).trans (hBf f)
  have hgap : ∀ f : Site l → ℝ, (2 * t)⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) ≤
      f ⬝ᵥ (L *ᵥ f) := fun f => by
    have h1 := hlo f
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    have h2 := hBf f
    have h3 := hB0 f
    rw [Matrix.zero_mulVec, dotProduct_zero] at h3
    have h4 : (2 * t)⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f)) =
        (1 / 2) * (t⁻¹ * (f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f))) := by
      field_simp
    rw [h4]
    nlinarith
  obtain ⟨hdet, hent⟩ := be_gap_inv (V := 2 * t) ht hLT hgap
  have hL0 : LoewnerLe 0 L := fun f => by
    rw [Matrix.zero_mulVec, dotProduct_zero]
    exact (mul_nonneg (by positivity) (stb_off_form f).1).trans (hgap f)
  obtain ⟨hs1, hd1, -, -⟩ := stb_offInv hBT hBP hBdet (show 1 + Δ ≠ 0 by linarith)
  obtain ⟨hs2, hd2, -, -⟩ := stb_offInv hBT hBP hBdet (show 1 - Δ ≠ 0 by linarith)
  have hlo' := loewner_offConstInv_anti hLT (by rw [transpose_smul, hBT]) hL0 hLP
    (by rw [Matrix.smul_mul, hBP, smul_zero]) hdet hhi
  rw [hs1, hBB] at hlo'
  have hhi' := loewner_offConstInv_anti (by rw [transpose_smul, hBT]) hLT
    (by simpa using stb_smul_mono hB0 (show (0 : ℝ) ≤ 1 - Δ by linarith))
    (by rw [Matrix.smul_mul, hBP, smul_zero]) hLP hd2 hlo
  rw [hs2, hBB] at hhi'
  have hK1 : LoewnerLe ((1 / 2 : ℝ) • U) (offConstInv L) := fun f =>
    (stb_smul_mono hU0 (by rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith) f).trans
      (hlo' f)
  refine ⟨hgap, hdet, hent, fun f => ?_, hK1, fun f =>
    (hhi' f).trans (stb_smul_mono hU0 (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
      f)⟩
  have h1 := hK1 f
  have h2 := hU0 f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h2 ⊢
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  linarith

end Forms

/-! ### The normalized inverse -/

section NormInv

/-- `𝓛` of the base data along a branch is symmetric and kills constants on the branch
domain (the Ward identities). -/
theorem stb_lap {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hRS : RealSym H0)
    (hγ : 0 < γ) (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)}
    (hν : IsBranch' H0 E γ ν U) {q : (Site l → ℝ) × ℝ} (hq : q ∈ U) :
    (baseBranch H0 E γ Y ν q).Lapᵀ = (baseBranch H0 E γ Y ν q).Lap ∧
      (baseBranch H0 E γ Y ν q).Lap * constProj = 0 := by
  obtain ⟨hC, hrow, -⟩ := loc_wardU hRS hγ hY hν hq
  set d := baseBranch H0 E γ Y ν q with hd
  have hm : d.m ≠ 0 := by
    change 1 / (γ * Y) ≠ 0
    positivity
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [RespData.Lap, transpose_apply, Matrix.sub_apply, diagonal_apply, of_apply,
      RespData.T0, hC a b, eq_comm (a := b)]
    split_ifs with h
    · rw [h]
    · rfl
  · have hrow' : ∀ a, ∑ c, d.T0 a c = d.mass a := fun a => by
      simp only [RespData.T0, ← Finset.sum_div, hrow a]
      field_simp
    ext a b
    simp only [Matrix.mul_apply, constProj, of_apply, Matrix.zero_apply, RespData.Lap,
      Matrix.sub_apply, ← Finset.sum_mul, Finset.sum_sub_distrib, diagonal_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow', sub_self, zero_mul]

/-- The derivative of a real function read in `ℂ` is real. -/
theorem stb_fderiv_ofReal {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E' → ℝ) (x v : E') :
    fderiv ℝ (fun z => ((f z : ℝ) : ℂ)) x v = ((fderiv ℝ f x v : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h
    rw [h]
    rfl
  · have hg : ¬ DifferentiableAt ℝ (fun z => ((f z : ℝ) : ℂ)) x := by
      intro hg
      apply hf
      have := Complex.reCLM.differentiableAt.comp x hg
      simpa [Function.comp_def] using this
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hg]
    simp

/-- A real bracket `v∑_y B_y² ≼ KΠ₀` of real symmetric `B_y` bounds the complex bracket:
`v∑_y‖B_y w‖² ≤ K‖w‖²`. -/
theorem stb_realBracket {ι : Type*} [Fintype ι] (BK : ι → Matrix (Site l) (Site l) ℝ)
    (hsym : ∀ y, (BK y)ᵀ = BK y) {v K : ℝ} (hK : 0 ≤ K)
    (h : LoewnerLe (v • ∑ y, BK y * BK y) (K • offConst)) (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖(((BK y).map Complex.ofReal) *ᵥ w) p‖ ^ 2 ≤ K * ∑ p, ‖w p‖ ^ 2 := by
  set a : Site l → ℝ := fun q => (w q).re with ha
  set b : Site l → ℝ := fun q => (w q).im with hb
  have happ : ∀ (M : Matrix (Site l) (Site l) ℝ) p, ‖((M.map Complex.ofReal) *ᵥ w) p‖ ^ 2 =
      (M *ᵥ a) p ^ 2 + (M *ᵥ b) p ^ 2 := fun M p => by
    have hre : (((M.map Complex.ofReal) *ᵥ w) p).re = (M *ᵥ a) p := by
      simp [ha, mulVec, dotProduct, Complex.re_sum]
    have him : (((M.map Complex.ofReal) *ᵥ w) p).im = (M *ᵥ b) p := by
      simp [hb, mulVec, dotProduct, Complex.im_sum]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hform : ∀ f : Site l → ℝ, f ⬝ᵥ ((v • ∑ y, BK y * BK y) *ᵥ f) =
      v * ∑ y, ∑ p, (BK y *ᵥ f) p ^ 2 := fun f => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym y]
    simp only [dotProduct, sq]
  have hKf : ∀ f : Site l → ℝ, f ⬝ᵥ ((K • offConst) *ᵥ f) ≤ K * f ⬝ᵥ f := fun f => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (stb_off_form f).2 hK
  have h1 := (h a).trans (hKf a)
  have h2 := (h b).trans (hKf b)
  rw [hform] at h1 h2
  have e : v * ∑ y, ∑ p, ‖(((BK y).map Complex.ofReal) *ᵥ w) p‖ ^ 2 =
      v * (∑ y, ∑ p, (BK y *ᵥ a) p ^ 2) + v * ∑ y, ∑ p, (BK y *ᵥ b) p ^ 2 := by
    simp only [happ, Finset.sum_add_distrib, mul_add]
  have e2 : ∑ p, ‖w p‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp only [dotProduct, ← Finset.sum_add_distrib, ha, hb]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [e, e2]
  linarith

/-- The real part of a complex form at a real vector is at most the operator norm. -/
theorem stb_re_form (M : Matrix (Site l) (Site l) ℂ) (h : Site l → ℝ) :
    |h ⬝ᵥ ((M.map Complex.re) *ᵥ h)| ≤ opNorm M * (h ⬝ᵥ h) := by
  set hc : Site l → ℂ := fun a => ((h a : ℝ) : ℂ) with hhc
  have e : h ⬝ᵥ ((M.map Complex.re) *ᵥ h) = (star hc ⬝ᵥ (M *ᵥ hc)).re := by
    simp [hhc, dotProduct, mulVec, Complex.re_sum, Finset.mul_sum, mul_comm, mul_left_comm]
  have e2 : ∑ a, ‖hc a‖ ^ 2 = h ⬝ᵥ h := by
    simp [hhc, dotProduct, sq]
  have h0 : 0 ≤ opNorm M := Real.sInf_nonneg fun t ht => ht.1
  have hs : 0 ≤ ∑ a, ‖hc a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((stb_dot_cs _ _).trans ?_)
  calc Real.sqrt (∑ a, ‖hc a‖ ^ 2) * Real.sqrt (∑ a, ‖(M *ᵥ hc) a‖ ^ 2) ≤
      Real.sqrt (∑ a, ‖hc a‖ ^ 2) * (opNorm M * Real.sqrt (∑ a, ‖hc a‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (stb_op_sqrt h0 (opNormLe_opNorm M) hc) (Real.sqrt_nonneg _)
    _ = opNorm M * (h ⬝ᵥ h) := by
        rw [← e2, mul_left_comm, Real.mul_self_sqrt hs]

/-- Reading a real matrix in `ℂ` on either side commutes with taking real parts. -/
theorem stb_re_mul (A : Matrix (Site l) (Site l) ℝ) (P : Matrix (Site l) (Site l) ℂ) :
    (P * A.map Complex.ofReal).map Complex.re = P.map Complex.re * A ∧
      (A.map Complex.ofReal * P).map Complex.re = A * P.map Complex.re := by
  refine ⟨?_, ?_⟩ <;> ext a b <;> simp [Matrix.mul_apply, Complex.re_sum]

/-- The normalized primitive: for `U = S²`, `SW = Π₀` with `S`, `W` symmetric and a complex `P`
with `PΠ = ΠP = 0` and `‖WPW‖ ≤ t`, `−tU ≼ Re P ≼ tU`. -/
theorem stb_conv {S W U : Matrix (Site l) (Site l) ℝ} (hST : Sᵀ = S) (hWT : Wᵀ = W)
    (hSS : S * S = U) (hSW : S * W = offConst) {P : Matrix (Site l) (Site l) ℂ}
    (hPP : P * constProj.map Complex.ofReal = 0) (hPP' : constProj.map Complex.ofReal * P = 0)
    {t : ℝ} (ht : opNorm (W.map Complex.ofReal * P * W.map Complex.ofReal) ≤ t) :
    LoewnerLe (P.map Complex.re) (t • U) ∧ LoewnerLe (-(t • U)) (P.map Complex.re) := by
  set X := P.map Complex.re with hX
  have hXP : X * constProj = 0 := by
    rw [hX, ← (stb_re_mul constProj P).1, hPP]
    ext a b
    simp
  have hPX : constProj * X = 0 := by
    rw [hX, ← (stb_re_mul constProj P).2, hPP']
    ext a b
    simp
  have hWS : W * S = offConst := by
    have h := congrArg transpose hSW
    rwa [transpose_mul, hST, hWT, stb_proj.2.2.2.2.2] at h
  have hXe : Sᵀ * (W * X * W) * S = X := by
    rw [hST, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSW, Matrix.mul_assoc, hWS, offConst,
      Matrix.sub_mul, Matrix.one_mul, hPX, sub_zero, Matrix.mul_sub, Matrix.mul_one, hXP,
      sub_zero]
  have hWXW : W * X * W = (W.map Complex.ofReal * P * W.map Complex.ofReal).map Complex.re := by
    rw [(stb_re_mul W _).1, (stb_re_mul W P).2]
  have key : ∀ f : Site l → ℝ, |f ⬝ᵥ (X *ᵥ f)| ≤ t * (f ⬝ᵥ (U *ᵥ f)) := fun f => by
    have h1 := stb_dot_conj S (W * X * W) f
    rw [hXe, hWXW] at h1
    have h2 := stb_dot_conj S 1 f
    rw [Matrix.mul_one, hST, hSS, Matrix.one_mulVec] at h2
    rw [h1, h2]
    refine (stb_re_form _ _).trans (mul_le_mul_of_nonneg_right ht ?_)
    exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact (le_abs_self _).trans (key f)
  · rw [neg_mulVec, dotProduct_neg, smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [neg_abs_le (f ⬝ᵥ (X *ᵥ f)), key f]

/-- `U_s ≼ 2tΠ₀` from `U₀ ≼ tI` and `c₀⁻¹(e^s − 1) ≤ t`, `U_s = U₀ + c₀⁻¹(e^s − 1)Π₀` of (13.1). -/
theorem stb_refU_le {L₀ : Matrix (Site l) (Site l) ℝ} {c₀ s t : ℝ}
    (hT : (refU L₀ c₀ 0)ᵀ = refU L₀ c₀ 0) (hP : refU L₀ c₀ 0 * constProj = 0)
    (h0 : LoewnerLe (refU L₀ c₀ 0) (t • 1)) (hc : c₀⁻¹ * (Real.exp s - 1) ≤ t) :
    LoewnerLe (refU L₀ c₀ s) ((2 * t) • offConst) := fun f => by
  have e : refU L₀ c₀ s = refU L₀ c₀ 0 + (c₀⁻¹ * (Real.exp s - 1)) • offConst := by
    simp [refU]
  have h1 := stb_U_off hT hP h0 f
  have h2 := (stb_off_form f).1
  rw [e, add_mulVec, dotProduct_add]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
  nlinarith

end NormInv

/-! ### The scalar observables at a node -/

/-- The row bound `∑_j|u_j(x)|² ≤ C_W J₀/K` of the noise of the field (`loc_facts` at
`C₀ = 4/3`). -/
def stepTestBound_Loc (CW a : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (H0 : Matrix (Site L) (Site L) ℂ) (E γ Y 𝔟 : ℝ)
      (ν : (Site L → ℝ) × ℝ → Site L → ℂ) (U : Set ((Site L → ℝ) × ℝ)) (p : (Site L → ℝ) × ℝ),
    BranchState' H0 E γ Y a (4 / 3) 𝔟 ν U p → ∀ x, ∑ j, ‖(baseBranch H0 E γ Y ν p).u j x‖ ^ 2 ≤
      CW * ((baseBranch H0 E γ Y ν p).J 0 / (baseBranch H0 E γ Y ν p).m)

/-- The free reference `U_r` of (13.1) at the free root `m`. -/
def stepTestBound_Uref (E 𝔪 : ℝ) (m : ℂ) (r : ℝ) : Matrix (Site l) (Site l) ℝ :=
  refU (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).Lap
    ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m) r

/-- The bracket clause of (13.14) [cl:primitive] for a real symmetric base (`cl_inverse'` at
`C₀ = 4/3`) for `𝔪 ≥ 𝔪₀` and `l ≤ 𝔪^{C_L}`. -/
def stepTestBound_Inv (C 𝔪₀ a cg Cg aE CL : ℝ) : Prop :=
  ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 → ∀ (L : ℕ) [NeZero L], 𝔪 ^ 4 ≤ (L : ℝ) → (L : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot L E (1 / 𝔪) m → FreeGapHyp L 𝔪 E m cg Cg →
    ∀ (H0 : Matrix (Site L) (Site L) ℂ) (ν : (Site L → ℝ) × ℝ → Site L → ℂ)
      (U : Set ((Site L → ℝ) × ℝ)) (p : (Site L → ℝ) × ℝ),
      BranchState' H0 E (1 / 𝔪) m.im a (4 / 3) 𝔪 ν U p → 0 ≤ p.2 →
    let d := baseBranch H0 E (1 / 𝔪) m.im ν p
    let Kd := offConstInv d.Lap
    let Nr : Site L → Matrix (Site L) (Site L) ℝ := fun j =>
      (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p j).map Complex.re
    (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
    LoewnerLe ((1 / 2 : ℝ) • stepTestBound_Uref E 𝔪 m p.2) Kd →
    LoewnerLe Kd ((2 : ℝ) • stepTestBound_Uref E 𝔪 m p.2) →
      ∀ r : ℝ, p.2 ≤ r → LoewnerLe (Kd * offConstInv (stepTestBound_Uref E 𝔪 m r) * Kd)
        ((2 : ℝ) • Kd) →
        LoewnerLe (∑ j, (Kd * Nr j * Kd) * offConstInv (stepTestBound_Uref E 𝔪 m r) *
          (Kd * Nr j * Kd)) ((C * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m +
            𝔪 ^ (-(1 / 2 : ℝ)))) • stepTestBound_Uref E 𝔪 m r)

/-- `c₀⁻¹(e^s − 1) ≤ V²` for the free reference `c₀ = Y³/𝔪²` of (13.1), `Y ≥ 1/8`,
`𝔪 ≥ 2048`, `0 ≤ s ≤ 60 log 𝔪` and `V ≥ 𝔪^{64}`. -/
theorem stb_c0 {E 𝔪 s V : ℝ} {m : ℂ} (h𝔪 : 2048 ≤ 𝔪) (hY : 1 / 8 ≤ m.im)
    (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪) (hV : 𝔪 ^ 64 ≤ V) :
    ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m)⁻¹ * (Real.exp s - 1) ≤
      V ^ 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY0 : 0 < m.im := by linarith
  have e : ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) fun _ => m).m)⁻¹ = 𝔪 ^ 2 / m.im ^ 3 := by
    simp only [clData, remVar, neg_zero, Real.exp_zero]
    field_simp
  have he : Real.exp s ≤ 𝔪 ^ 60 := by
    calc Real.exp s ≤ Real.exp (60 * Real.log 𝔪) := Real.exp_le_exp.2 hs
      _ = 𝔪 ^ 60 := by
          rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
            Real.exp_log (by positivity)]
  have hY3 : (1 / 8 : ℝ) ^ 3 ≤ m.im ^ 3 := by gcongr
  have h1 : 𝔪 ^ 2 / m.im ^ 3 ≤ 512 * 𝔪 ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos h𝔪0 2]
  have h2 : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs0]
  have h3 : 512 * 𝔪 ^ 2 * 𝔪 ^ 60 ≤ 𝔪 ^ 64 := by
    have : 512 ≤ 𝔪 ^ 2 := by nlinarith
    have e2 : 𝔪 ^ 64 = 𝔪 ^ 2 * 𝔪 ^ 2 * 𝔪 ^ 60 := by ring
    rw [e2]
    gcongr
  have hV1 : 1 ≤ V := le_trans (one_le_pow₀ (by linarith)) hV
  rw [e]
  calc 𝔪 ^ 2 / m.im ^ 3 * (Real.exp s - 1) ≤ 512 * 𝔪 ^ 2 * 𝔪 ^ 60 :=
        mul_le_mul h1 (by linarith) h2 (by positivity)
    _ ≤ V := h3.trans hV
    _ ≤ V ^ 2 := by nlinarith

/-- Reading real matrices in `ℂ` commutes with products. -/
theorem stb_ofReal_mul (A B : Matrix (Site l) (Site l) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext a b
  simp [Matrix.mul_apply]

/-- The bracket of a diagonal coefficient: if `v ≤ βΔs` and `β∑_y|D_{y,p}|² ≤ K` at every `p`,
then `v∑_y‖diag(D_y)w‖² ≤ KΔs‖w‖²`. -/
theorem stb_diagBracket (D : Site l → Site l → ℂ) {v β Δs K : ℝ} (hv : v ≤ β * Δs)
    (hΔs : 0 ≤ Δs) (hD : ∀ p, β * ∑ y, ‖D y p‖ ^ 2 ≤ K) (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖(diagonal (D y) *ᵥ w) p‖ ^ 2 ≤ K * Δs * ∑ p, ‖w p‖ ^ 2 := by
  have e : ∀ y p, ‖(diagonal (D y) *ᵥ w) p‖ ^ 2 = ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 := fun y p => by
    rw [mulVec_diagonal, norm_mul, mul_pow]
  simp only [e]
  have h0 : 0 ≤ ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc v * ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 ≤ β * Δs * ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hv h0
    _ = Δs * ∑ p : Site l, ‖w p‖ ^ 2 * (β * ∑ y : Site l, ‖D y p‖ ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ Δs * ∑ p : Site l, ‖w p‖ ^ 2 * K := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (hD p) (sq_nonneg _)) hΔs
    _ = K * Δs * ∑ p, ‖w p‖ ^ 2 := by
        rw [← Finset.sum_mul]
        ring

/-- On a small ball `W` around a point `p` of the domain of a branch with the primitive caps, if
`𝓛 + Π` is invertible at `p` with inverse entries at most `4V²`, then on `W` it stays invertible
and the entries of `𝒦 = 𝓛⁻¹` on the range of `Π₀` are `C³` with derivatives of order `1` to `3`
at most `C_kV⁶K₁³(8V³)⁴`, `K₁ = 65600V²T⁶`, on `N = V` sites. -/
theorem stb_K_node {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y V T Ck : ℝ}
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hP : BaseExpand_Prim H0 E γ ν U V T) (hγ : 0 < γ) (hY : 0 < Y) (hγY : γ * Y ≤ V ^ 2)
    (hpU : p ∈ U) (hCk : BaseExpand_Kcap l Ck) (hN : (Fintype.card (Site l) : ℝ) = V)
    (hdet : IsUnit ((baseBranch H0 E γ Y ν p).Lap + constProj).det)
    (hinv : ∀ a b, |((baseBranch H0 E γ Y ν p).Lap +
      (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ 4 * V ^ 2) :
    ∃ W : Set ((Site l → ℝ) × ℝ), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      (∀ q ∈ W, IsUnit ((baseBranch H0 E γ Y ν q).Lap + constProj).det) ∧
      ∀ a b, ContDiffOn ℝ 3 (fun q => ((offConstInv (baseBranch H0 E γ Y ν q).Lap).map
          fun x => (x : ℂ)) a b) W ∧
        ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ j (fun q' =>
          ((offConstInv (baseBranch H0 E γ Y ν q').Lap).map fun x => (x : ℂ)) a b) q‖ ≤
          Ck * V ^ 6 * (65600 * V ^ 2 * T ^ 6) ^ 3 * (8 * V ^ 3) ^ 4 := by
  have hT1 := hP.one_le_T
  have hV1 := hP.one_le
  set K₁ := 65600 * V ^ 2 * T ^ 6 with hK₁def
  have hK₁ : 1 ≤ K₁ := by
    have h1 : 1 ≤ V ^ 2 := one_le_pow₀ hV1
    have h2 : 1 ≤ T ^ 6 := one_le_pow₀ hT1
    nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hP.isOpen p hpU
  set rW := min ε (1 / (8 * V ^ 4 * K₁)) with hrW
  have hr0 : 0 < rW := lt_min hε (by positivity)
  set W := {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < rW} with hW
  obtain ⟨hWo, hWc, hWn⟩ := be_W p rW
  have hpW : p ∈ W := by simp [hW, hr0]
  have hWr : ∀ q ∈ W, ‖q - p‖ ≤ rW := fun q hq => (hWn q).trans (le_of_lt hq)
  have hWU : W ⊆ U := fun q hq => hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact ((hWn q).trans_lt hq).trans_le (min_le_left _ _))
  have hcap : ∀ a b, branchStep_cap U (fun q => (baseBranch H0 E γ Y ν q).Lap a b) K₁ :=
    fun a b => be_cap_lap hP hγ hY hγY a b
  have hF : ∀ a b, ContDiffOn ℝ 3 (fun q => (baseBranch H0 E γ Y ν q).Lap a b) W :=
    fun a b => (hcap a b).2.1.mono hWU
  have hD1 : ∀ q ∈ W, ∀ a b,
      ‖iteratedFDeriv ℝ 1 (fun q' => (baseBranch H0 E γ Y ν q').Lap a b) q‖ ≤ K₁ :=
    fun q hq a b => (hcap a b).2.2 q (hWU hq) 1 (by norm_num)
  have hsmall : (Fintype.card (Site l) : ℝ) ^ 2 * (4 * V ^ 2) * (K₁ * rW) ≤ 1 / 2 := by
    rw [hN]
    have h1 : rW ≤ 1 / (8 * V ^ 4 * K₁) := min_le_right _ _
    have hV0 : 0 < V := by linarith
    have hK0 : 0 < K₁ := by linarith
    have h2 : V ^ 2 * (4 * V ^ 2) * K₁ * (1 / (8 * V ^ 4 * K₁)) = 1 / 2 := by
      field_simp
      ring
    calc V ^ 2 * (4 * V ^ 2) * (K₁ * rW) = V ^ 2 * (4 * V ^ 2) * K₁ * rW := by ring
      _ ≤ V ^ 2 * (4 * V ^ 2) * K₁ * (1 / (8 * V ^ 4 * K₁)) := by gcongr
      _ = 1 / 2 := h2
  have hpert := be_Kpert (F := fun q => (baseBranch H0 E γ Y ν q).Lap) hWo hWc hpW hF hD1 hWr
    hdet hinv hsmall
  have hK₂ : 1 ≤ 8 * V ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hV1]
  have hinvW : ∀ q ∈ W, ∀ a b, |((baseBranch H0 E γ Y ν q).Lap +
      (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ 8 * V ^ 3 := fun q hq a b => by
    have h := (hpert q hq).2 a b
    rw [hN] at h
    exact h.trans (le_of_eq (by ring))
  have hDW : ∀ q ∈ W, ∀ j ∈ Finset.Icc 1 3, ∀ a b,
      ‖iteratedFDeriv ℝ j (fun q' => (baseBranch H0 E γ Y ν q').Lap a b) q‖ ≤ K₁ :=
    fun q hq j hj a b => (hcap a b).2.2 q (hWU hq) j (Finset.mem_Icc.mp hj).2
  refine ⟨W, hWo, hpW, hWU, fun q hq => (hpert q hq).1, fun a b => ?_⟩
  have key := hCk (fun q => (baseBranch H0 E γ Y ν q).Lap) W K₁ (8 * V ^ 3) hWo hF
    (fun q hq => (hpert q hq).1) hK₁ hK₂ hDW hinvW a b
  rw [hN] at key
  have e : (fun q => ((offConstInv (baseBranch H0 E γ Y ν q).Lap).map fun x => (x : ℂ)) a b) =
      Complex.ofRealLI ∘ fun q => offConstInv (baseBranch H0 E γ Y ν q).Lap a b := rfl
  rw [e]
  refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn key.1, fun q hq j hj => ?_⟩
  rw [LinearIsometry.norm_iteratedFDeriv_comp_left Complex.ofRealLI
    (key.1.contDiffAt (hWo.mem_nhds hq)) (by exact_mod_cast (Finset.mem_Icc.mp hj).2)]
  exact key.2 q hq j hj

/-- The noise of `𝒦 = F⁻¹` on the range of `Π₀` (the inverse rule of §13.2): for a symmetric
`C²` family `F` killing constants on an open `W ∋ p`, with `F(p) + Π` invertible, the noise of `𝒦`
is `√β R_y` read in `ℂ`, `R_y = −β^{−1/2}𝒦(p)N_y𝒦(p)` with `N_y` the (real) noise of `F`, and
`R_y` is symmetric and kills constants. -/
theorem stb_K_noise {F : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℝ}
    {W : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hW : IsOpen W) (hp : p ∈ W) (hF : ∀ a b, ContDiffOn ℝ 2 (fun q => F q a b) W)
    (hsym : ∀ q ∈ W, (F q)ᵀ = F q) (hPi : ∀ q ∈ W, F q * constProj = 0)
    (hdet : IsUnit (F p + constProj).det) (y : Site l) :
    noiseM γ (fun q => (offConstInv (F q)).map fun x => (x : ℂ)) p y =
      ((Real.sqrt (remVar γ p.2) : ℝ) : ℂ) • ((-(Real.sqrt (remVar γ p.2))⁻¹) •
        (offConstInv (F p) * (noiseM γ (fun q => (F q).map fun x => (x : ℂ)) p y).map
          Complex.re * offConstInv (F p))).map (fun x => (x : ℂ)) ∧
    (offConstInv (F p) * (noiseM γ (fun q => (F q).map fun x => (x : ℂ)) p y).map
          Complex.re * offConstInv (F p))ᵀ =
      offConstInv (F p) * (noiseM γ (fun q => (F q).map fun x => (x : ℂ)) p y).map
          Complex.re * offConstInv (F p) ∧
    offConstInv (F p) * (noiseM γ (fun q => (F q).map fun x => (x : ℂ)) p y).map
          Complex.re * offConstInv (F p) * constProj = 0 := by
  have hβ : 0 < remVar γ p.2 := mul_pos hγ (Real.exp_pos _)
  have hsq : 0 < Real.sqrt (remVar γ p.2) := Real.sqrt_pos.2 hβ
  have hsqc : ((Real.sqrt (remVar γ p.2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  obtain ⟨hrule, -⟩ := offConstInv_rule hγ.le hW hp hF hsym hPi hdet
  obtain ⟨hKP, -, -, hKT⟩ := stb_K (hsym p hp) (hPi p hp) hdet
  set Nr := (noiseM γ (fun q => (F q).map fun x => (x : ℂ)) p y).map Complex.re with hNr
  have hreal : noiseM γ (fun q => (F q).map fun x => (x : ℂ)) p y = Nr.map fun x => (x : ℂ) := by
    ext a b
    simp only [hNr, noiseM, noiseCoef, of_apply, Matrix.map_apply]
    rw [stb_fderiv_ofReal (fun Z => F (Z, p.2) a b), ← Complex.ofReal_mul, Complex.ofReal_re]
  have hNsym : Nrᵀ = Nr := by
    ext a b
    simp only [transpose_apply, hNr, noiseM, noiseCoef, of_apply, Matrix.map_apply]
    have hopen : IsOpen {Z : Site l → ℝ | (Z, p.2) ∈ W} :=
      hW.preimage (continuous_id.prodMk continuous_const)
    have hev : (fun Z => ((F (Z, p.2) b a : ℝ) : ℂ)) =ᶠ[nhds p.1]
        fun Z => ((F (Z, p.2) a b : ℝ) : ℂ) := by
      filter_upwards [hopen.mem_nhds (show (p.1, p.2) ∈ W from hp)] with Z hZ
      have h := congrFun (congrFun (hsym _ hZ) a) b
      simp only [transpose_apply] at h
      rw [h]
    rw [hev.fderiv_eq]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hrule y
    simp only at h1
    rw [h1, hreal, ← stb_ofReal_mul, ← stb_ofReal_mul]
    ext a b
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv]
    field_simp
  · rw [transpose_mul, transpose_mul, hKT, hNsym, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hKP, Matrix.mul_zero]

/-- The normalized bracket of the noise of `𝒦`: for `R_y = −β^{−1/2}𝒦N_y𝒦`, `U = S²`,
`W² = U⁻¹`, `SW = Π₀` with `S`, `W` symmetric, the bracket
`∑_y(𝒦N_y𝒦)U⁻¹(𝒦N_y𝒦) ≼ cU` of (13.14) [cl:primitive], `v ≤ βΔs` and `c ≤ θ` give
`v∑_y(WR_yW)² ≼ θΔsΠ₀`. -/
theorem stb_K_bracket {Kd S W Ur : Matrix (Site l) (Site l) ℝ}
    {Nr : Site l → Matrix (Site l) (Site l) ℝ} {β v Δs c θ : ℝ} (hβ : 0 < β)
    (hST : Sᵀ = S) (hWT : Wᵀ = W) (hSS : S * S = Ur) (hSW : S * W = offConst)
    (hWW : W * W = offConstInv Ur)
    (hM : LoewnerLe (∑ y, (Kd * Nr y * Kd) * offConstInv Ur * (Kd * Nr y * Kd)) (c • Ur))
    (hv0 : 0 ≤ v) (hv : v ≤ β * Δs) (hc : c ≤ θ) (hθ : 0 ≤ θ) :
    LoewnerLe (v • ∑ y, (W * ((-(Real.sqrt β)⁻¹) • (Kd * Nr y * Kd)) * W) *
        (W * ((-(Real.sqrt β)⁻¹) • (Kd * Nr y * Kd)) * W)) ((θ * Δs) • offConst) := by
  have hWS : W * S = offConst := by
    have h := congrArg transpose hSW
    rwa [transpose_mul, hST, hWT, stb_proj.2.2.2.2.2] at h
  have hWUW : Wᵀ * (c • Ur) * W = c • offConst := by
    rw [hWT, Matrix.mul_smul, Matrix.smul_mul, ← hSS, ← Matrix.mul_assoc, hWS, Matrix.mul_assoc,
      hSW, stb_proj.2.2.2.2.1]
  have hconj := loewner_conj W hM
  rw [hWUW] at hconj
  have hsq : (-(Real.sqrt β)⁻¹) * (-(Real.sqrt β)⁻¹) = β⁻¹ := by
    rw [neg_mul_neg, ← mul_inv, Real.mul_self_sqrt hβ.le]
  have e : ∑ y, (W * ((-(Real.sqrt β)⁻¹) • (Kd * Nr y * Kd)) * W) *
      (W * ((-(Real.sqrt β)⁻¹) • (Kd * Nr y * Kd)) * W) =
      β⁻¹ • (Wᵀ * (∑ y, (Kd * Nr y * Kd) * offConstInv Ur * (Kd * Nr y * Kd)) * W) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, hWT, ← hWW, Matrix.mul_assoc]
  intro f
  rw [e]
  have h1 := hconj f
  have h2 := (stb_off_form f).1
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
  have hvb : v * β⁻¹ ≤ Δs := by
    rw [← div_eq_mul_inv, div_le_iff₀ hβ]
    linarith
  have hvb0 : 0 ≤ v * β⁻¹ := by positivity
  calc v * (β⁻¹ * (f ⬝ᵥ ((Wᵀ * (∑ y, (Kd * Nr y * Kd) * offConstInv Ur * (Kd * Nr y * Kd)) *
        W) *ᵥ f))) = (v * β⁻¹) * (f ⬝ᵥ ((Wᵀ * (∑ y, (Kd * Nr y * Kd) * offConstInv Ur *
          (Kd * Nr y * Kd)) * W) *ᵥ f)) := by ring
    _ ≤ (v * β⁻¹) * (c * (f ⬝ᵥ (offConst *ᵥ f))) := mul_le_mul_of_nonneg_left h1 hvb0
    _ ≤ (v * β⁻¹) * (θ * (f ⬝ᵥ (offConst *ᵥ f))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc h2) hvb0
    _ ≤ Δs * (θ * (f ⬝ᵥ (offConst *ᵥ f))) :=
        mul_le_mul_of_nonneg_right hvb (mul_nonneg hθ h2)
    _ = θ * Δs * (f ⬝ᵥ (offConst *ᵥ f)) := by ring

section ScNode

variable {n : ℕ} {Ωs : Fin (n + 1) → Type}

set_option maxHeartbeats 1000000 in
-- the field, the normalized inverse and their caps share the node context
/-- At a node of stage `j` before the stop, under the hypotheses of the node lemma at `V = l²`,
of Proposition 7 [cl:out] and of (13.13)–(13.14) [cl:inverse, cl:primitive]: the observables
`ν/y_i`, `Q`, `𝒫^♮` have the bracket `v_i∑_y‖∂_yF w‖² ≤ θΔs_i‖w‖²` (and its adjoint form),
`θ = 2C_θ𝔟^{−d/18}`; the four observables of the chaos tests have Hessians in the potential with
entries at most `K = 128T³ + C_kV⁶K₁³(8V³)⁴`, `K₁ = 65600V²T⁶`, `T = (C_d + 16)V^{A+2}`; `𝒦` is
`C²` in the potential; and its derivative `∂_y𝒦 = R_y` is real symmetric, kills constants and has
the normalized bracket `v_i∑_y(WR_yW)² ≼ θΔs_iΠ₀` for `W² = U_r⁻¹`, `S² = U_r`, `SW = Π₀`,
`s_i ≤ r ≤ s_i + 1`. -/
theorem stb_sc_node {Cd A Can CW Ck Cinv 𝔪i a a' cg Cg aE CL Cθ : ℝ} (hCd : 0 < Cd)
    (hA : 0 ≤ A) (hbr : stepTestBound_Branch Cd A) (hCan : stepTestBound_Analytic Can a)
    (hCan0 : 0 < Can) (hCW : stepTestBound_Loc CW a') (hCk : BaseExpand_Kcap l Ck)
    (hCk0 : 0 < Ck) (hInv : stepTestBound_Inv Cinv 𝔪i a' cg Cg aE CL) (hCi : 0 < Cinv)
    (hCθ : Can ≤ Cθ ∧ CW ≤ Cθ ∧ 3 * Cinv ≤ 2 * Cθ)
    (E 𝔪 𝔟 ρ CP Bs C ϑ V : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hk : StrictMono k) (h𝔪 : 2048 ≤ 𝔪) (hY8 : 1 / 8 ≤ m.im) (h𝔟 : 1 < 𝔟)
    (hC : 0 ≤ C) (hji : k j ≤ i) (hij : i < k (j + 1))
    (hord : stageOrd E 𝔪 𝔟 ρ CP Bs C ϑ m g c k ω i)
    (hQ : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4) (hδ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) (hV : (l : ℝ) ^ 2 = V) (hV64 : 𝔪 ^ 64 ≤ V)
    (hβV : (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V) (hρ : 0 < ρ)
    (hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ))
    (hPS : PolySize (stageData E 𝔪 𝔟 ρ m g c k ω i) 𝔟 a)
    (hPS' : PolySize (stageData E 𝔪 𝔟 ρ m g c k ω i) 𝔪 a')
    (h𝔪i : 𝔪i ≤ 𝔪) (hl4 : 𝔪 ^ 4 ≤ (l : ℝ)) (hlC : (l : ℝ) ≤ 𝔪 ^ CL) (hE : |E| ≤ 𝔪 ^ (-aE))
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) (hcg : 0 < cg)
    (hs0 : 0 ≤ gridTime g i) (hs : gridTime g i ≤ 60 * Real.log 𝔪)
    (hU0 : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m 0) (V ^ 2 • 1))
    (hm12 : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔟 ^ (-(dExp / 18))) :
    (∀ X ∈ scObs (l := l), ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y *ᵥ w) p‖ ^ 2 ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2) ∧
    (∀ X ∈ scObs (l := l) ++ [kObs], ∀ a a' y y' : Site l,
      ‖stageHess (stageObsFn E 𝔪 𝔟 ρ m g c k ω j X i) (gridX g (1 / 𝔪) i ω) a a' y y'‖ ≤
        128 * ((Cd + 16) * V ^ (A + 2)) ^ 3 + Ck * V ^ 6 *
          (65600 * V ^ 2 * ((Cd + 16) * V ^ (A + 2)) ^ 6) ^ 3 * (8 * V ^ 3) ^ 4) ∧
    (∀ a b : Site l, ContDiffAt ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs i Z a b)
      (gridX g (1 / 𝔪) i ω)) ∧
    ∃ R : Site l → Matrix (Site l) (Site l) ℝ,
      (∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j kObs i y = (R y).map Complex.ofReal) ∧
      (∀ y, (R y)ᵀ = R y) ∧ (∀ y, R y * constProj = 0) ∧
      ∀ r, gridTime g i ≤ r → r ≤ gridTime g i + 1 → ∀ S W : Matrix (Site l) (Site l) ℝ,
        Sᵀ = S → Wᵀ = W → S * S = stepTestBound_Uref E 𝔪 m r → S * W = offConst →
        W * W = offConstInv (stepTestBound_Uref E 𝔪 m r) →
        LoewnerLe (g.stepVarN (1 / 𝔪) i • ∑ y, (W * R y * W) * (W * R y * W))
          ((Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i)) • offConst) := by
  have hY : 0 < m.im := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV' : (l : ℝ) ^ 2 ≤ V := hV.le
  have hsm := stb_sm_node hCd hA hbr hCan hCan0 E 𝔪 𝔟 ρ CP Bs C ϑ V m g c k ω j i hk h𝔪0 hY h𝔟
    hji hij hord hQ hδ hVm hV' hβV hρ hρle hPS
  obtain ⟨hRS, hbranch, hpU, hdat, hloc, hP⟩ := stb_node hCd hA hbr E 𝔪 𝔟 ρ CP Bs C ϑ V m g c k
    ω j i hk h𝔪0 hY h𝔟 hji hij hord hQ hδ hVm hV' hβV hρ hρle
  set H0 := stageBase m.im c ω (j + 1) with hH0
  set ν₀ := (stageRoot E 𝔪 𝔟 ρ m g c k ω i).getD 0 with hν₀
  set p : (Site l → ℝ) × ℝ := (gridX g (1 / 𝔪) i ω, gridTime g i) with hp
  set ν := stepTestBound_nu H0 E (1 / 𝔪) ρ ν₀ with hν
  set U := stepTestBound_U V ρ p with hU
  set d := stageData E 𝔪 𝔟 ρ m g c k ω i with hd
  set T := (Cd + 16) * V ^ (A + 2) with hT
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  have hT1 := hP.one_le_T
  have hV1 := hP.one_le
  have hVT : V ≤ T := (le_self_pow₀ hV1 two_ne_zero).trans hP.sq_le
  obtain ⟨-, hO⟩ := hord
  have hO' : OrdScalar d (clData E (1 / 𝔪) m.im (0, 0) fun _ => m)
      ((clData E (1 / 𝔪) m.im (0, 0) fun _ => m).β / (clData E (1 / 𝔪) m.im (0, 0) fun _ => m).m)
      (gridTime g i) m 𝔟 (Real.log 𝔪) (capB Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (gridTime g i))
      CP C (C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)) := hO
  have hy2 : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := by
    intro x
    have h1 := hO'.1 x
    have h2 : (m / (m.im : ℂ)).im = 1 := by
      rw [Complex.div_ofReal_im, div_self hY.ne']
    have h3 := Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))
    rw [Complex.sub_im, h2] at h3
    have := abs_le.1 (h3.trans (h1.trans hδ))
    change 1 / 2 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 2
    constructor <;> linarith [this.1, this.2]
  have hy : ∀ x, 0 < d.y x := fun x => by linarith [(hy2 x).1]
  have hmass : ∀ x, 0 < d.mass x := fun x =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (hPS.2.1 x).1
  have hm0 : 0 < d.m := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hPS.2.2.1
  have hh : 0 < d.h := by
    have h1 := hmass (Classical.arbitrary _)
    unfold RespData.mass at h1
    exact pos_of_mul_pos_left h1 (sq_nonneg _)
  have hQd : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    stb_op_mono (Real.rpow_nonneg (by linarith) _) hQ hO'.2.2.2.1
  have hinv : InvBound d (4 / 3) := (invBound_iff_opNormLe d (4 / 3) hh hy).mpr (stp_invCap hQd)
  have hbd : d = baseBranch H0 E (1 / 𝔪) m.im ν p := hdat
  have hst' : BranchState' H0 E (1 / 𝔪) m.im a' (4 / 3) 𝔪 ν U p := by
    refine ⟨hRS, hγ, hY, by linarith, hbranch, hpU, ?_, ?_⟩
    · rw [← hbd]; exact hinv
    · rw [← hbd]; exact hPS'
  -- the size `ε = J₀/K` of the node
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun x => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (hmass z).le (by simp)) (sq_nonneg _)
  have hε0 : 0 ≤ d.J 0 / d.m := div_nonneg hJ0 hm0.le
  have hε1 : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
    rw [div_le_iff₀ hm0]
    have := hO'.2.2.2.2.2.1.trans hO'.2.2.2.2.2.2.1
    linarith
  have hdE : 0 < dExp := by norm_num [dExp]
  have hb18 : 0 ≤ 𝔟 ^ (-(dExp / 18)) := Real.rpow_nonneg (by linarith) _
  have hθ : (d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m ≤ 2 * 𝔟 ^ (-(dExp / 18)) := by
    have h1 : (d.J 0 / d.m) ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-(dExp / 18)) := by
      calc (d.J 0 / d.m) ^ (2 / 3 : ℝ) ≤ (𝔟 ^ (-(dExp / 12))) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow hε0 hε1 (by norm_num)
        _ = 𝔟 ^ (-(dExp / 18)) := by
            rw [← Real.rpow_mul (by linarith)]
            congr 1
            ring
    have h2 : 𝔟 ^ (-(dExp / 12)) ≤ 𝔟 ^ (-(dExp / 18)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟.le (by linarith)
    linarith
  have hε2 : d.J 0 / d.m ≤ 2 * 𝔟 ^ (-(dExp / 18)) := by
    have := Real.rpow_nonneg hε0 (2 / 3 : ℝ)
    linarith
  have hCθ0 : 0 ≤ Cθ := by linarith [hCθ.1]
  have hθ0 : 0 ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by positivity
  have hβ : 0 < remVar (1 / 𝔪) (gridTime g i) := mul_pos hγ (Real.exp_pos _)
  have hsq : 0 < Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) := Real.sqrt_pos.2 hβ
  have hsqc : ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hsq.ne'
  have hv := stb_stepVar g hγ.le i
  have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
    sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
  have hUo : IsOpen U := hbranch.1
  have hw0 : ∀ w : Site l → ℂ, 0 ≤ ∑ p, ‖w p‖ ^ 2 := fun w =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hHbig : 0 ≤ Ck * V ^ 6 * (65600 * V ^ 2 * T ^ 6) ^ 3 * (8 * V ^ 3) ^ 4 := by
    have : 0 ≤ V := by linarith
    positivity
  -- the field `ν/y_i`
  have hIm : ∀ a, 0 < (ν p a).im := fun a =>
    lt_of_lt_of_le (by positivity) (hP.field p hpU a).2
  set ca : Site l → ℂ := fun a => ((((ν p a).im)⁻¹ : ℝ) : ℂ) with hca
  set Xf : RespData l → RespData l → Matrix (Site l) (Site l) ℂ :=
    fun d₀ d => diagonal fun a => d.ν a / ((d₀.y a : ℝ) : ℂ) with hXf
  have hfield : ∀ a b Z, stageObsFn E 𝔪 𝔟 ρ m g c k ω j Xf i Z a b =
      if a = b then ν (Z, p.2) a * ca a else 0 := by
    intro a b Z
    have hYc : (m.im : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
    have hyd : d.y a = (ν p a).im / m.im := by
      rw [hbd]
      change (ν p a / (m.im : ℂ)).im = _
      rw [Complex.div_ofReal_im]
    have hIc : (((ν p a).im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hIm a).ne'
    simp only [stageObsFn, hXf, hloc Z, diagonal_apply]
    split_ifs with hab
    · subst hab
      change ν (Z, p.2) a / (m.im : ℂ) / ((d.y a : ℝ) : ℂ) = ν (Z, p.2) a * ca a
      rw [hyd, hca]
      push_cast
      field_simp
    · rfl
  have hDf : ∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j Xf i y =
      diagonal fun a => (baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
        ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) := by
    intro y
    ext a b
    simp only [stepTestBound_D, of_apply]
    have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j Xf i Z a b) =
        fun Z => if a = b then ν (Z, p.2) a * ca a else 0 := funext (hfield a b)
    rw [e]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true, diagonal_apply_eq]
      have hdiff : DifferentiableAt ℝ (fun Z => ν (Z, p.2) a) p.1 := by
        have h1 : DifferentiableAt ℝ (fun q => ν q a) p :=
          ((hP.cap_nu a).2.1.contDiffAt (hP.isOpen.mem_nhds hpU)).differentiableAt
            (by norm_num)
        exact h1.comp (f := fun Z => (Z, p.2)) p.1
          (differentiableAt_id.prodMk (differentiableAt_const _))
      rw [fderiv_mul_const hdiff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hco := (baseBranch_coeff hst' y a).1
      simp only [noiseCoef] at hco
      have hIc : (((ν p a).im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hIm a).ne'
      have hD : fderiv ℝ (fun Z => ν (Z, p.2) a) p.1 (Pi.single y 1) =
          (((ν p a).im : ℝ) : ℂ) * (baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
            ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) := by
        rw [eq_div_iff hsqc, mul_comm]
        exact hco
      rw [hD, hca]
      push_cast
      field_simp
    · simp [hab]
  have hfieldCap : ∀ a b, branchStep_cap U (fun q => if a = b then ν q a * ca a else 0)
      (16 * V * T) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hc : ‖ca a‖ ≤ 2 * V := by
        rw [hca, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hIm a)),
          inv_le_comm₀ (hIm a) (by positivity)]
        exact (hP.field p hpU a).2
      have h1 := be_cap_mul hP.isOpen (hP.cap_nu a) (be_cap_const (U := U) hc)
      simp only [ite_true]
      exact be_cap_mono h1 (le_of_eq (by ring))
    · simp only [hab, ite_false]
      exact be_cap_const (by rw [norm_zero]; positivity)
  -- the normalized inverse at the node
  have hs1 : gridTime g i ≤ 60 * Real.log 𝔪 := hs
  have hfs := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap (gridTime g i) hs0
  have hf0 := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap 0 le_rfl
  have hUs : LoewnerLe (stepTestBound_Uref (l := l) E 𝔪 m (gridTime g i))
      ((2 * V ^ 2) • offConst) :=
    stb_refU_le hf0.1 hf0.2.2.1 hU0 (stb_c0 h𝔪 hY8 hs0 hs hV64)
  obtain ⟨hLT, hLP⟩ := stb_lap (Y := m.im) hRS hγ hY hbranch hpU
  have hΔ0 : 0 ≤ C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) := by
    have := Real.rpow_nonneg hY.le (-(0.15 : ℝ))
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 𝔟 by linarith) (-ϑ)
    positivity
  have hlo := hO'.2.1
  have hhi := hO'.2.2.1
  rw [hbd] at hlo hhi
  obtain ⟨-, hdetp, hentp, hK0, hKlo, hKhi⟩ := stb_Kd hfs.1 hfs.2.1 hfs.2.2.1 hfs.2.2.2 hLT hLP
    hΔ0 hδ (t := 2 * V ^ 2) (by nlinarith) hUs hlo hhi
  have hent4 : ∀ a b, |((baseBranch H0 E (1 / 𝔪) m.im ν p).Lap +
      (constProj : Matrix (Site l) (Site l) ℝ))⁻¹ a b| ≤ 4 * V ^ 2 := fun a b =>
    (hentp a b).trans (le_of_eq (by ring))
  have hYV : m.im ≤ V := by
    have : 0 ≤ 2 / m.im := by positivity
    linarith [norm_nonneg m]
  have hγY : 1 / 𝔪 * m.im ≤ V ^ 2 := by
    have h1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; linarith
    nlinarith
  have hN : (Fintype.card (Site l) : ℝ) = V := by
    rw [← hV]
    simp [Fintype.card_prod, ZMod.card, sq]
  obtain ⟨W, hWo, hpW, hWU, -, hKc⟩ := stb_K_node hP hγ hY hγY hpU hCk hN hdetp hent4
  obtain ⟨hKP, -, -, hKT⟩ := stb_K hLT hLP hdetp
  have hnoiseK := fun y => stb_K_noise (F := fun q => (baseBranch H0 E (1 / 𝔪) m.im ν q).Lap)
    hγ hWo hpW (fun a b => ((be_cap_lap hP hγ hY hγY a b).2.1.mono hWU).of_le (by norm_num))
    (fun q hq => (stb_lap hRS hγ hY hbranch (hWU hq)).1)
    (fun q hq => (stb_lap hRS hγ hY hbranch (hWU hq)).2) hdetp y
  set Kd := offConstInv (baseBranch H0 E (1 / 𝔪) m.im ν p).Lap with hKd
  set Nr : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
    (noiseM (1 / 𝔪) (baseLap H0 E (1 / 𝔪) m.im ν) p y).map Complex.re with hNr
  set R : Site l → Matrix (Site l) (Site l) ℝ := fun y =>
    (-(Real.sqrt (remVar (1 / 𝔪) (gridTime g i)))⁻¹) • (Kd * Nr y * Kd) with hR
  have hDK : ∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j kObs i y = (R y).map Complex.ofReal := by
    intro y
    have h1 : noiseM (1 / 𝔪) (fun q => (offConstInv (baseBranch H0 E (1 / 𝔪) m.im ν q).Lap).map
        fun x => (x : ℂ)) p y = ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ) •
          stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j kObs i y := by
      ext a b
      simp only [noiseM, noiseCoef, stepTestBound_D, of_apply, Matrix.smul_apply, smul_eq_mul]
      rfl
    have h2 := (hnoiseK y).1
    rw [h1] at h2
    exact smul_right_injective _ hsqc h2
  have hKfun : ∀ a b, (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs i Z a b) =
      fun Z => (fun q => ((offConstInv (baseBranch H0 E (1 / 𝔪) m.im ν q).Lap).map
        fun x => (x : ℂ)) a b) (Z, p.2) := fun a b => rfl
  refine ⟨?_, ?_, ?_, R, hDK, fun y => ?_, fun y => ?_, ?_⟩
  · -- the brackets of `ν/y_i`, `Q`, `𝒫^♮`
    intro X hX w
    simp only [scObs, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · change g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j Xf i y *ᵥ w) p‖ ^ 2 ≤ _ ∧
        g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j Xf i y)ᴴ *ᵥ w) p‖ ^ 2 ≤ _
      simp only [hDf, diagonal_conjTranspose]
      have hrow := hCW l H0 E (1 / 𝔪) m.im 𝔪 ν U p hst'
      rw [← hbd] at hrow
      have hK : CW * (d.J 0 / d.m) ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) :=
        mul_le_mul hCθ.2.1 hε2 hε0 hCθ0
      have hD : ∀ (D : Site l → Site l → ℂ), (∀ y a, ‖D y a‖ ^ 2 =
          ‖(baseBranch H0 E (1 / 𝔪) m.im ν p).u y a‖ ^ 2 / remVar (1 / 𝔪) (gridTime g i)) →
          ∀ a, remVar (1 / 𝔪) (gridTime g i) * ∑ y, ‖D y a‖ ^ 2 ≤ CW * (d.J 0 / d.m) := by
        intro D hDn a
        simp only [hDn]
        rw [← Finset.sum_div, mul_div_cancel₀ _ hβ.ne']
        rw [← hbd]
        exact hrow a
      have hn1 : ∀ y a, ‖(baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
          ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ)‖ ^ 2 =
          ‖(baseBranch H0 E (1 / 𝔪) m.im ν p).u y a‖ ^ 2 / remVar (1 / 𝔪) (gridTime g i) := by
        intro y a
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsq.le, div_pow,
          Real.sq_sqrt hβ.le]
      have hn2 : ∀ y a, ‖star ((baseBranch H0 E (1 / 𝔪) m.im ν p).u y a /
          ((Real.sqrt (remVar (1 / 𝔪) (gridTime g i)) : ℝ) : ℂ))‖ ^ 2 =
          ‖(baseBranch H0 E (1 / 𝔪) m.im ν p).u y a‖ ^ 2 / remVar (1 / 𝔪) (gridTime g i) := by
        intro y a
        rw [norm_star, hn1]
      refine ⟨(stb_diagBracket _ hv.2 hΔs (hD _ hn1) w).trans ?_,
        (stb_diagBracket _ hv.2 hΔs (hD _ hn2) w).trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hΔs) (hw0 w)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hΔs) (hw0 w)
    · have h := (hsm (fun _ d => analyticQ d.G d.β) (by simp [smObs])).1 w
      have hc : Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2 ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2 := by
        gcongr
        exact hCθ.1
      exact ⟨h.1.trans hc, h.2.trans hc⟩
    · have h := (hsm (fun _ d => pNat d) (by simp [smObs])).1 w
      have hc : Can * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2 ≤ Cθ * (2 * 𝔟 ^ (-(dExp / 18))) * (gridTime g (i + 1) - gridTime g i) *
          ∑ p, ‖w p‖ ^ 2 := by
        gcongr
        exact hCθ.1
      exact ⟨h.1.trans hc, h.2.trans hc⟩
  · -- the Hessians
    intro X hX a a' y y'
    have hT3 : 0 ≤ 128 * T ^ 3 := by positivity
    simp only [scObs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · have e : (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j Xf i Z a a') =
          fun Z => (fun q => if a = a' then ν q a * ca a else 0) (Z, p.2) :=
        funext (hfield a a')
      change ‖iteratedFDeriv ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j Xf i Z a a') p.1
        ![Pi.single y 1, Pi.single y' 1]‖ ≤ _
      rw [e]
      refine (stb_quad_le hUo (hfieldCap a a').2.1 hpU y y').trans
        (((hfieldCap a a').2.2 p hpU 2 (by norm_num)).trans ?_)
      have h1 : V * T ≤ T * T := mul_le_mul_of_nonneg_right hVT (by linarith)
      have h2 : T * T ≤ T ^ 3 := by nlinarith
      linarith
    · exact ((hsm (fun _ d => analyticQ d.G d.β) (by simp [smObs])).2 a a' y y').trans
        (by linarith)
    · exact ((hsm (fun _ d => pNat d) (by simp [smObs])).2 a a' y y').trans (by linarith)
    · change ‖iteratedFDeriv ℝ 2 (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs i Z a a') p.1
        ![Pi.single y 1, Pi.single y' 1]‖ ≤ _
      rw [hKfun a a']
      refine (stb_quad_le hWo (hKc a a').1 hpW y y').trans
        (((hKc a a').2 p hpW 2 (by simp)).trans ?_)
      linarith
  · -- `𝒦` is `C²` at the node
    intro a b
    rw [hKfun a b]
    have h3 : ContDiffAt ℝ 3 (fun q => ((offConstInv (baseBranch H0 E (1 / 𝔪) m.im ν q).Lap).map
        fun x => (x : ℂ)) a b) p := (hKc a b).1.contDiffAt (hWo.mem_nhds hpW)
    exact (h3.comp (f := fun Z => (Z, p.2)) p.1
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by norm_num)
  · simp only [hR, transpose_smul]
    congr 1
    exact (hnoiseK y).2.1
  · simp only [hR, Matrix.smul_mul]
    have h : Kd * Nr y * Kd * constProj = 0 := (hnoiseK y).2.2
    rw [h, smul_zero]
  · -- the normalized bracket of `𝒦`
    intro r hr1 hr2 S W' hST hWT hSS hSW hWW
    have hr0 : 0 ≤ r := hs0.trans hr1
    have hfr := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap r hr0
    have hcomp := (refU_comparable 𝔪 h𝔪0 l E m cg Cg hcg hm hgap hs0 hr1 hr2).1
    have hK2r : LoewnerLe Kd ((2 : ℝ) • stepTestBound_Uref E 𝔪 m r) := fun f => by
      have h1 := hKhi f
      have h2 := hcomp f
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have hsand := loewner_sandwich (by norm_num) hKT hfr.1 hK0 hKP hfr.2.2.1 hfr.2.2.2 hK2r
    have hyb : ∀ x, 1 / 2 ≤ (baseBranch H0 E (1 / 𝔪) m.im ν p).y x ∧
        (baseBranch H0 E (1 / 𝔪) m.im ν p).y x ≤ 2 := by
      rw [← hbd]; exact hy2
    have hI := hInv 𝔪 h𝔪i l hl4 hlC E hE m hm hgap H0 ν U p hst' hs0
    dsimp only at hI
    have hM := hI hyb hKlo hKhi r hr1 hsand
    have hc : Cinv * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))) ≤
        Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by
      have h1 : (d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ)) ≤
          3 * 𝔟 ^ (-(dExp / 18)) := by linarith
      calc Cinv * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m + 𝔪 ^ (-(1 / 2 : ℝ))) ≤
          Cinv * (3 * 𝔟 ^ (-(dExp / 18))) := mul_le_mul_of_nonneg_left h1 hCi.le
        _ = (3 * Cinv) * 𝔟 ^ (-(dExp / 18)) := by ring
        _ ≤ (2 * Cθ) * 𝔟 ^ (-(dExp / 18)) := mul_le_mul_of_nonneg_right hCθ.2.2 hb18
        _ = Cθ * (2 * 𝔟 ^ (-(dExp / 18))) := by ring
    rw [hbd] at hc
    exact stb_K_bracket (Kd := Kd) (Nr := Nr) (Ur := stepTestBound_Uref E 𝔪 m r) hβ hST hWT hSS
      hSW hWW hM hv.1 hv.2 hc hθ0

end ScNode

/-! ### The failure bound of the normalized inverse tests -/

section InvFail

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- A real matrix read in `ℂ` has as adjoint its transpose read in `ℂ`. -/
theorem stb_ofReal_conjT (M : Matrix (Site l) (Site l) ℝ) :
    (M.map Complex.ofReal)ᴴ = Mᵀ.map Complex.ofReal := by
  ext a b
  simp [conjTranspose_apply]

/-- The normalized inverse tests (13.14) [cl:primitive] of stage `j` fail with conditional
probability at most `⌈2L₀⌉·2N exp(−tol²/(8θT))`, when before the stop the derivative of `𝒦` is a
real symmetric `R_y` killing constants with the normalized bracket `v_i∑_y(WR_yW)² ≼ θΔs_iΠ₀` for
every reference time `r ∈ [s_i, s_i + 1]` (`U_r = S²`, `W² = U_r⁻¹`, `SW = Π₀`), and the stage
has length at most `T`. -/
theorem stb_invFail (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (E 𝔪 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (hk : StrictMono k)
    (hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => c.Φ j ω i)
    (hV : ∀ j i, Measurable[gridPast (k j)] fun ω => c.V j ω i) (hY : m.im ≠ 0) (h𝔪 : 0 < 𝔪)
    (OK : GridSpace (Site l) n Ωs → ℕ → Prop)
    (hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i})
    {L₀ tol θ T : ℝ} (j : ℕ) (htol : 0 < tol) (hθ : 0 < θ)
    (hT : 0 < T) (hTj : gridTime g (k (j + 1)) - gridTime g (k j) ≤ T)
    (hU : ∀ r, 0 ≤ r → (stepTestBound_Uref (l := l) E 𝔪 m r)ᵀ = stepTestBound_Uref E 𝔪 m r ∧
      LoewnerLe 0 (stepTestBound_Uref (l := l) E 𝔪 m r) ∧
      stepTestBound_Uref (l := l) E 𝔪 m r * constProj = 0 ∧
      IsUnit (stepTestBound_Uref (l := l) E 𝔪 m r + constProj).det)
    (hd : ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j → ∀ a b : Site l,
      DifferentiableAt ℝ (fun Z => stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs i Z a b)
        (gridX g (1 / 𝔪) i ω))
    (hR : ∀ ω i, k j ≤ i → i < k j + stageStop (OK ω) k j →
      ∃ R : Site l → Matrix (Site l) (Site l) ℝ,
        (∀ y, stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j kObs i y = (R y).map Complex.ofReal) ∧
        (∀ y, (R y)ᵀ = R y) ∧ (∀ y, R y * constProj = 0) ∧
        ∀ r, gridTime g i ≤ r → r ≤ gridTime g i + 1 → ∀ S W : Matrix (Site l) (Site l) ℝ,
          Sᵀ = S → Wᵀ = W → S * S = stepTestBound_Uref E 𝔪 m r → S * W = offConst →
          W * W = offConstInv (stepTestBound_Uref E 𝔪 m r) →
          LoewnerLe (g.stepVarN (1 / 𝔪) i • ∑ y, (W * R y * W) * (W * R y * W))
            ((θ * (gridTime g (i + 1) - gridTime g i)) • offConst)) :
    Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      {ω | InvTestOK E 𝔪 𝔟 ρ m g c k OK L₀ tol ω j}ᶜ
      (⌈2 * L₀⌉₊ * (2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * (θ * T))))) := by
  classical
  have hγ : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  set τ : GridSpace (Site l) n Ωs → ℕ := fun ω => stageStop (OK ω) k j with hτdef
  have hτ : IsStopIdx (k j) τ := stb_stop_isStopIdx OK k j hOK
  have hkj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  have hb : ∀ ω, k j + τ ω ≤ k (j + 1) := fun ω => by
    have := stepTestProb_stop_le (OK ω) k j
    simp only [hτdef]
    omega
  have hvn : ∀ i, n ≤ i → g.stepVarN (1 / 𝔪) i = 0 := fun i hi => by
    simp [GridNodes.stepVarN, not_lt.2 hi]
  have hθT : 0 < θ * T := mul_pos hθ hT
  set σ := Real.sqrt (θ * T) with hσdef
  have hσ : 0 < σ := Real.sqrt_pos.2 hθT
  have hσ2 : σ ^ 2 = θ * T := Real.sq_sqrt hθT.le
  -- the reference times of the windows and the square roots of the references
  set ι := Finset.Icc 1 ⌈2 * L₀⌉₊ with hι
  set rr : ι → ℝ := fun t => min (gridTime g (k j) + ((t : ℕ) : ℝ)) (gridTime g (k (j + 1)))
    with hrr
  have hrr0 : ∀ t, 0 ≤ rr t := fun t =>
    le_min (by have := stb_time_nonneg g (k j); positivity) (stb_time_nonneg g _)
  have hSW : ∀ t, ∃ S W : Matrix (Site l) (Site l) ℝ, Sᵀ = S ∧ Wᵀ = W ∧
      S * S = stepTestBound_Uref E 𝔪 m (rr t) ∧
      W * W = offConstInv (stepTestBound_Uref E 𝔪 m (rr t)) ∧ S * W = offConst ∧
      S * constProj = 0 ∧ W * constProj = 0 := fun t =>
    offConst_sqrt (hU _ (hrr0 t)).1 (hU _ (hrr0 t)).2.1 (hU _ (hrr0 t)).2.2.1 (hU _ (hrr0 t)).2.2.2
  choose S W hST hWT hSS hWW hSWo _ _ using hSW
  -- the windowed coefficients
  set B : ι → ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ :=
    fun t i y ω => if rr t - 1 ≤ gridTime g i ∧ gridTime g i ≤ rr t then
      (W t).map Complex.ofReal * stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j kObs i y ω *
        (W t).map Complex.ofReal else 0 with hBdef
  have hBmeas : ∀ t i y, Measurable[gridPast i] (B t i y) := by
    intro t i y
    simp only [hBdef]
    split_ifs
    · exact stp_mmul (stp_mmul measurable_const (stb_B_meas E 𝔪 𝔟 ρ m g c k OK j hk.monotone hΦ
        hV hY hOK stepTestProb_kObs_borel i y)) measurable_const
    · exact measurable_const
  have hBD : ∀ ω i, k j ≤ i → i < k j + τ ω → ∀ y,
      stepTestBound_B E 𝔪 𝔟 ρ m g c k OK j kObs i y ω =
        stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j kObs i y := by
    intro ω i h1 h2 y
    have hc : k j ≤ i ∧ i < k j + stageStop (OK ω) k j := ⟨h1, h2⟩
    simp only [stepTestBound_B, stepTestBound_D, hc, and_self, ↓reduceIte]
    ext a b
    simp only [of_apply]
    exact stepTestProb_dq_eq (hd ω i h1 h2 a b) _
  -- the bracket of a windowed coefficient at a node before the stop
  have hnode : ∀ t ω i, k j ≤ i → i < k j + τ ω → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) i * ∑ y, ∑ p, ‖(B t i y ω *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
      g.stepVarN (1 / 𝔪) i * ∑ y, ∑ p, ‖((B t i y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
    intro t ω i h1 h2 w
    have hΔ : 0 ≤ θ * (gridTime g (i + 1) - gridTime g i) :=
      mul_nonneg hθ.le (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))
    have hW0 : 0 ≤ θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 :=
      mul_nonneg hΔ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    by_cases hw : rr t - 1 ≤ gridTime g i ∧ gridTime g i ≤ rr t
    · obtain ⟨R, hDR, hRT, -, hbr⟩ := hR ω i h1 h2
      have hBe : ∀ y, B t i y ω = (W t * R y * W t).map Complex.ofReal := by
        intro y
        simp only [hBdef, hw, and_self, ↓reduceIte, hBD ω i h1 h2 y, hDR y, stb_ofReal_mul]
      have hsym : ∀ y, (W t * R y * W t)ᵀ = W t * R y * W t := fun y => by
        rw [transpose_mul, transpose_mul, hWT, hRT, Matrix.mul_assoc]
      have hbr' := hbr (rr t) hw.2 (by linarith [hw.1]) (S t) (W t) (hST t) (hWT t) (hSS t)
        (hSWo t) (hWW t)
      have h1' := stb_realBracket (fun y => W t * R y * W t) hsym hΔ hbr' w
      have hH : ∀ y, ((W t * R y * W t).map Complex.ofReal)ᴴ =
          (W t * R y * W t).map Complex.ofReal := fun y => by
        rw [stb_ofReal_conjT, hsym]
      simp only [hBe, hH]
      exact ⟨h1', h1'⟩
    · have hB0 : ∀ y, B t i y ω = 0 := fun y => by simp only [hBdef, hw, ↓reduceIte]
      simp only [hB0, conjTranspose_zero, zero_mulVec, Pi.zero_apply, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero]
      exact ⟨hW0, hW0⟩
  have hPr : ∀ t : ι, Return.JointFailureBound (gridMeasure (ι := Site l) P) (gridPast (k j))
      {ω | ∃ k₁ k₂ : ℕ, k j ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (k j + τ ω) n ∧
        tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B t i y ω)}
      (2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2))) := by
    intro t
    have hcap : ∀ (ω : GridSpace (Site l) n Ωs) (w : Site l → ℂ),
        (∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖(B t i y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2) ∧
        ∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), g.stepVarN (1 / 𝔪) i *
          ∑ y, ∑ p, ‖((B t i y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
      intro ω w
      have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hst := stb_sum_step g hkj.le ((min_le_left (k j + τ ω) n).trans (hb ω))
      have hfin : θ * (∑ i ∈ Finset.Ico (k j) (min (k j + τ ω) n),
          (gridTime g (i + 1) - gridTime g i)) * ∑ p, ‖w p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
        rw [hσ2]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hst.trans hTj) hθ.le) hW0
      have hmem : ∀ i ∈ Finset.Ico (k j) (min (k j + τ ω) n), k j ≤ i ∧ i < k j + τ ω :=
        fun i hi => ⟨(Finset.mem_Ico.1 hi).1, (Finset.mem_Ico.1 hi).2.trans_le (min_le_left _ _)⟩
      refine ⟨le_trans ?_ hfin, le_trans ?_ hfin⟩
      · refine le_trans (Finset.sum_le_sum (g := fun i =>
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2) fun i hi => ?_)
          (le_of_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]))
        obtain ⟨h1, h2⟩ := hmem i hi
        exact (hnode t ω i h1 h2 w).1
      · refine le_trans (Finset.sum_le_sum (g := fun i =>
          θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2) fun i hi => ?_)
          (le_of_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]))
        obtain ⟨h1, h2⟩ := hmem i hi
        exact (hnode t ω i h1 h2 w).2
    exact condPrim_test P g hγ hσ htol.le (k j) (B t) (hBmeas t) τ hτ (fun ω w => (hcap ω w).1)
      (fun ω w => (hcap ω w).2)
  -- the inclusion
  have hsub : {ω | InvTestOK E 𝔪 𝔟 ρ m g c k OK L₀ tol ω j}ᶜ ⊆
      ⋃ t : ι, {ω | ∃ k₁ k₂ : ℕ, k j ≤ k₁ ∧ k₁ ≤ k₂ ∧ k₂ ≤ min (k j + τ ω) n ∧
        tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂, ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B t i y ω)} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hω
    intro e he1 he2 r k₁ k₂ h1 h2 h3 hwin
    set t : ι := ⟨e, Finset.mem_Icc.2 ⟨he1, he2⟩⟩ with ht
    have hrt : rr t = r := rfl
    have hwin' : ∀ i ∈ Finset.Ico k₁ k₂, rr t - 1 ≤ gridTime g i ∧ gridTime g i ≤ rr t := hwin
    set F := stageObsFn E 𝔪 𝔟 ρ m g c k ω j kObs with hF
    have hnode' : ∀ i ∈ Finset.Ico k₁ (min k₂ n), k j ≤ i ∧ i < k j + τ ω ∧
        (rr t - 1 ≤ gridTime g i ∧ gridTime g i ≤ rr t) := fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      exact ⟨h1.trans hi1, lt_of_lt_of_le (hi2.trans_le (min_le_left _ _)) h3,
        hwin' i (Finset.mem_Ico.2 ⟨hi1, hi2.trans_le (min_le_left _ _)⟩)⟩
    have e1 : gridPrimitive g (1 / 𝔪) F ω k₁ k₂ =
        ∑ i ∈ Finset.Ico k₁ (min k₂ n), ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j kObs i y := by
      unfold gridPrimitive
      rw [stb_sum_trim (n := n) _ (fun i hi => by rw [hvn i hi]; simp) k₁ k₂]
      rfl
    have hPc : ∀ i ∈ Finset.Ico k₁ (min k₂ n), ∀ y,
        stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j kObs i y * constProj.map Complex.ofReal = 0 ∧
        constProj.map Complex.ofReal * stepTestBound_D E 𝔪 𝔟 ρ m g c k ω j kObs i y = 0 := by
      intro i hi y
      obtain ⟨hi1, hi2, -⟩ := hnode' i hi
      obtain ⟨R, hDR, hRT, hRP, -⟩ := hR ω i hi1 hi2
      rw [hDR y, ← stb_ofReal_mul, ← stb_ofReal_mul, hRP y, stb_PX (hRT y) (hRP y)]
      simp
    have hPP : gridPrimitive g (1 / 𝔪) F ω k₁ k₂ * constProj.map Complex.ofReal = 0 := by
      rw [e1, Finset.sum_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Matrix.smul_mul, Finset.sum_mul]
      rw [Finset.sum_eq_zero fun y _ => by rw [Matrix.smul_mul, (hPc i hi y).1, smul_zero]]
      rw [smul_zero]
    have hPP' : constProj.map Complex.ofReal * gridPrimitive g (1 / 𝔪) F ω k₁ k₂ = 0 := by
      rw [e1, Finset.mul_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Matrix.mul_smul, Finset.mul_sum]
      rw [Finset.sum_eq_zero fun y _ => by rw [Matrix.mul_smul, (hPc i hi y).2, smul_zero]]
      rw [smul_zero]
    have e2 : (W t).map Complex.ofReal * gridPrimitive g (1 / 𝔪) F ω k₁ k₂ *
        (W t).map Complex.ofReal =
        ∑ i ∈ Finset.Ico k₁ (min k₂ n), ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
          ∑ y, ((drawAt ω i y : ℝ) : ℂ) • B t i y ω := by
      rw [e1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2, hiw⟩ := hnode' i hi
      rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      simp only [hBdef, hiw, and_self, ↓reduceIte, hBD ω i hi1 hi2 y]
    have hop : opNorm ((W t).map Complex.ofReal * gridPrimitive g (1 / 𝔪) F ω k₁ k₂ *
        (W t).map Complex.ofReal) ≤ tol := by
      rw [e2]
      by_cases h12 : k₁ ≤ min k₂ n
      · by_contra hc
        exact hnot t ⟨k₁, min k₂ n, h1, h12, min_le_min_right n h3, (not_le.1 hc).le⟩
      · rw [Finset.Ico_eq_empty_of_le (not_le.1 h12).le, Finset.sum_empty, stb_opNorm_zero]
        exact htol.le
    exact stb_conv (hST t) (hWT t) (hSS t) (hSWo t) hPP hPP' hop
  have hr1 : 0 ≤ 2 * (Fintype.card (Site l) : ℝ) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := by
    positivity
  refine stb_jfb_le (le_of_eq ?_) (stb_jfb_mono hsub (stb_jfb_iUnion (fun _ => hr1) hPr))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hι, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, hσ2]

end InvFail

end Anderson2D.Stage
