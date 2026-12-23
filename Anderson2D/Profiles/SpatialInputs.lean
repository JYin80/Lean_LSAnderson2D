module

public import Anderson2D.Profiles.KernelShift
public import Anderson2D.Profiles.StageAssembly
public import Anderson2D.Profiles.SpatialLower
public import Anderson2D.Profiles.ClipWeak
public import Anderson2D.Profiles.ApertureActive
public import Anderson2D.Profiles.ThresholdBound
public import Anderson2D.Profiles.PadBound
public import Anderson2D.Profiles.ReverseBound

/-!
# Infrastructure for the spatial inputs at the step data

Measurability on the clock grid, the averages of the step data of §45.2.6 as sums over the
clock steps, and the measurability and bounds of the integrands of (44.3) [eq:FS3]–(44.5)
[eq:FS5] at the step data.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Complex Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace Anderson2D.Variation

open Anderson2D.Transmission Anderson2D.Sampling Anderson2D.Boundary Anderson2D.Clock
open Anderson2D.Grid Anderson2D.Transmission.Resonant

/-! ### Measurability on the clock grid -/

section SiClock

open Anderson2D.Clock

variable {m n : ℕ}

/-- The seed of a node `k ≤ j` is measurable for the past of node `j`. -/
theorem si_seed_meas {j k : ℕ} (h : k ≤ j) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockSeedAt ω k := by
  unfold clockSeedAt
  by_cases hk : k < n + 1
  · simp only [dite_eq_left hk]
    exact measurable_iff_comap_le.2
      (le_sup_of_le_left (le_iSup₂_of_le (⟨k, hk⟩ : Fin (n + 1)) h le_rfl))
  · simp only [dite_eq_right hk]
    exact measurable_const

/-- The coin of a step before node `j` is measurable for the past of node `j`. -/
theorem si_coin_meas {i j : ℕ} (h : i < j) (a : Fin m) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockCoin ω i a :=
  (measurable_pi_apply a).comp
    (measurable_fst.comp (si_seed_meas (Nat.succ_le_of_lt h)))

/-- The event `{a ∈ A_i}`, `i ≤ j`, belongs to the past of node `j`. -/
theorem si_mem_rung_meas {i j : ℕ} (h : i ≤ j) (a : Fin m) :
    MeasurableSet[clockPast (Fin 1) n m j]
      {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} := by
  have hunion : {ω : ClockSpace (Fin 1) n m | a ∈ clockRung ω i} =
      ⋃ k, ⋃ (_ : k < i), (fun ω : ClockSpace (Fin 1) n m => clockCoin ω k a) ⁻¹' {true} := by
    ext ω
    simp [clockRung]
  rw [hunion]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    si_coin_meas (hk.trans_le h) a (measurableSet_singleton true)

/-- The shift `y_j(a)` as a sum over the steps before node `j`. -/
theorem si_shift_eq_sum (ω : ClockSpace (Fin 1) n m) (j : ℕ) (a : Fin m) :
    clockY ω j a = ∑ i ∈ Finset.range j,
      if clockCoin ω i a = true ∧ a ∉ clockRung ω i then (clockSeedAt ω (i + 1)).2 a else 0 := by
  induction j with
  | zero => simp [clockY, clockRung]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsucc : a ∈ clockRung ω (j + 1) ↔ a ∈ clockRung ω j ∨ clockCoin ω j a = true := by
      simp only [clockRung, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hc⟩
        · exact Or.inr hc
      · rintro (⟨i, hi, hc⟩ | hc)
        · exact ⟨i, Nat.lt_succ_of_lt hi, hc⟩
        · exact ⟨j, Nat.lt_succ_self j, hc⟩
    by_cases h : a ∈ clockRung ω j
    · rw [ite_eq_right fun hc => hc.2 h, add_zero]
      unfold clockY
      rw [ite_eq_left h, ite_eq_left (hsucc.2 (Or.inl h))]
    · have hzero : clockY ω j a = 0 := ite_eq_right h
      rw [hzero, zero_add]
      unfold clockY
      by_cases hc : clockCoin ω j a = true
      · rw [ite_eq_left (show _ ∧ _ from ⟨hc, h⟩), ite_eq_left (hsucc.2 (Or.inr hc))]
        have hex : ∃ i, clockCoin ω i a = true := ⟨j, hc⟩
        have hfind : Nat.find hex = j := by
          refine (Nat.find_eq_iff hex).2 ⟨hc, fun i hi hci => h ?_⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, hci⟩
        unfold clockShift
        rw [dite_eq_left hex, hfind]
      · have hterm : ¬(clockCoin ω j a = true ∧ a ∉ clockRung ω j) := fun h' => hc h'.1
        have hmem : a ∉ clockRung ω (j + 1) := fun h' => (hsucc.1 h').elim h hc
        rw [ite_eq_right hterm, ite_eq_right hmem]

/-- The shifts `y_j` are measurable for the past of node `j`. -/
theorem si_y_meas (j : ℕ) :
    Measurable[clockPast (Fin 1) n m j] fun ω : ClockSpace (Fin 1) n m => clockY ω j := by
  let := clockPast (Fin 1) n m j
  refine Measurable.of_eval fun a => ?_
  rw [funext fun ω : ClockSpace (Fin 1) n m => si_shift_eq_sum ω j a]
  refine Finset.measurable_sum _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 hi
  refine Measurable.ite ?_ ((measurable_pi_apply a).comp
    (measurable_snd.comp (si_seed_meas (Nat.succ_le_of_lt hij)))) measurable_const
  exact (si_coin_meas hij a (measurableSet_singleton true)).inter
    (si_mem_rung_meas hij.le a).compl

end SiClock

/-- A function of the sample and the state at node `k` is measurable on the grid space. -/
theorem si_grid_meas (e : Experiment) {n : ℕ} {β : Type*} [AddCommMonoid β]
    [MeasurableSpace β] [MeasurableAdd₂ β]
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → β}
    (hG : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) (k : ℕ) :
    Measurable fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k) := by
  have hsum : (fun ω : e.GridΩ n => G ω.1 (clockRung ω.2 k) (clockY ω.2 k)) =
      fun ω => ∑ A : Finset (Fin e.m),
        if clockRung ω.2 k = A then G ω.1 A (clockY ω.2 k) else 0 := by
    funext ω
    rw [Finset.sum_ite_eq Finset.univ (clockRung ω.2 k) fun A => G ω.1 A (clockY ω.2 k),
      ite_eq_left (Finset.mem_univ _)]
  rw [hsum]
  have hY : Measurable fun ω : ClockSpace (Fin 1) n e.m => clockY ω k :=
    (si_y_meas k).mono (gridPast_le k) le_rfl
  refine Finset.measurable_sum _ fun A _ => ?_
  refine Measurable.ite ?_ ((hG A).comp (measurable_fst.prodMk (hY.comp measurable_snd)))
    measurable_const
  have hinter : {ω : e.GridΩ n | clockRung ω.2 k = A} =
      Prod.snd ⁻¹' ⋂ a, {ω : ClockSpace (Fin 1) n e.m | a ∈ clockRung ω k ↔ a ∈ A} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hinter]
  refine measurable_snd (MeasurableSet.iInter fun a => ?_)
  have hm := gridPast_le k _ (si_mem_rung_meas (n := n) (m := e.m) le_rfl a)
  by_cases ha : a ∈ A
  · simpa only [ha, iff_true] using hm
  · simpa only [ha, iff_false, Set.compl_ofPred] using hm.compl

/-- The entries of the state at node `k` are measurable on the grid space. -/
theorem si_nodeS_meas (e : Experiment) {n : ℕ} (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ n => e.nodeS ω k i j :=
  si_grid_meas e (G := fun w A y => e.state w A y i j) (fun A => e.state_measurable A i j) k

/-- The samples with nonnegative strengths form a measurable set of the grid space. -/
theorem si_guard_meas (e : Experiment) {n : ℕ} :
    MeasurableSet {ω : e.GridΩ n | ∀ x, 0 ≤ ω.1.2 x} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x =>
    measurableSet_le measurable_const ((measurable_pi_apply x).comp
      (measurable_snd.comp measurable_fst))

/-- The guarded node state is entrywise measurable on the grid space. -/
theorem si_gS_meas (e : Experiment) {n : ℕ} (k : ℕ) (i j : Site e.N) :
    Measurable fun ω : e.GridΩ n =>
      (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) i j := by
  have : (fun ω : e.GridΩ n =>
      (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) i j) =
      fun ω => if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k i j
        else (1 : Matrix (Site e.N) (Site e.N) ℂ) i j := by
    funext ω; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite (si_guard_meas e) (si_nodeS_meas e k i j) measurable_const

/-- The guarded node state is a symmetric unitary for `0 ≤ τ ≤ 1`. -/
theorem si_gS_unitary (e : Experiment) (hτ0 : 0 ≤ e.τ) (hτ1 : e.τ ≤ 1) {n : ℕ}
    (ω : e.GridΩ n) (k : ℕ) :
    (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) ∈
        unitaryGroup (Site e.N) ℂ ∧
      (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ)ᵀ =
        (if ∀ x, 0 ≤ ω.1.2 x then e.nodeS ω k else 1 : Matrix (Site e.N) (Site e.N) ℂ) := by
  split_ifs with h
  · exact e.state_unitary hτ0 hτ1 h _ _
  · exact ⟨one_mem _, Matrix.transpose_one⟩

/-- Almost every grid sample has nonnegative strengths. -/
theorem si_guard_ae (e : Experiment) (hν : IsProbabilityMeasure e.shift) {n : ℕ}
    (gr : GridNodes n) : ∀ᵐ ω ∂e.gridLaw hν gr, ∀ x, 0 ≤ ω.1.2 x := by
  have h1 : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
    filter_upwards [e.law_marks] with w hw x
    rcases hw x with h | h
    · rw [h]
    · rw [h]; unfold markProb; positivity
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  exact Measure.quasiMeasurePreserving_fst.ae (p := fun w : e.Sample => ∀ x, 0 ≤ w.2 x) h1

/-- The grid law is finite. -/
theorem si_grid_fin (e : Experiment) (hν : IsProbabilityMeasure e.shift) {n : ℕ}
    (gr : GridNodes n) (hmass : e.law Set.univ ≤ 1) : IsFiniteMeasure (e.gridLaw hν gr) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have : ∀ _ : Fin e.m, IsProbabilityMeasure e.shift := fun _ => hν
  have := clockMeasure_isProb (m := e.m) (ι := Fin 1) gr fun _ => e.shift
  unfold Experiment.gridLaw
  infer_instance

/-! ### Node times -/

section SiTimes

variable {n : ℕ}

/-- The node times are nondecreasing. -/
theorem si_time_mono (g : GridNodes n) : Monotone (clockTime g) := by
  intro j j' h
  unfold clockTime
  by_cases hj' : j' ≤ n
  · rw [dite_eq_left (h.trans hj'), dite_eq_left hj']
    exact g.strictMono.monotone (Fin.mk_le_mk.2 h)
  · rw [dite_eq_right hj']
    by_cases hj : j ≤ n
    · rw [dite_eq_left hj]; exact g.strictMono.monotone (Fin.le_last _)
    · rw [dite_eq_right hj]

/-- The node times increase strictly up to the last node. -/
theorem si_time_lt (g : GridNodes n) {j j' : ℕ} (h : j < j') (hj' : j' ≤ n) :
    clockTime g j < clockTime g j' := by
  unfold clockTime
  rw [dite_eq_left (h.le.trans hj'), dite_eq_left hj']
  exact g.strictMono (Fin.mk_lt_mk.2 h)

/-- The steps are nonnegative. -/
theorem si_step_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockStep g k :=
  sub_nonneg.2 (si_time_mono g (Nat.le_succ k))

/-- The node times are nonnegative. -/
theorem si_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ clockTime g k := by
  have h0 : clockTime g 0 = 0 := by
    unfold clockTime
    rw [dite_eq_left (Nat.zero_le n)]
    exact g.time_zero
  rw [← h0]
  exact si_time_mono g (Nat.zero_le k)

/-- The last node at or before a node time is that node. -/
theorem si_gridIdx_time (g : GridNodes n) {i : ℕ} (hi : i ≤ n) :
    gridIdx g (clockTime g i) = i := by
  unfold gridIdx
  refine (Nat.findGreatest_eq_iff).2 ⟨hi, fun _ => le_rfl, fun j hij hjn h => ?_⟩
  exact absurd h (not_le.2 (si_time_lt g hij hjn))

/-- At a node time `s ≤ s_n`, the last node at or before `s` has time `s`, and every node
time below `s` belongs to an earlier node. -/
theorem si_gridIdx_node (g : GridNodes n) {i : ℕ} (hi : i ≤ n) {k : ℕ}
    (hk : clockTime g k < clockTime g i) : k < gridIdx g (clockTime g i) := by
  rw [si_gridIdx_time g hi]
  by_contra h
  exact absurd hk (not_lt.2 (si_time_mono g (not_lt.1 h)))

end SiTimes

/-! ### The averages of the step data -/

section SiAvg

/-- A finite sum of finite measures is finite. -/
theorem si_sum_fin {α ι : Type*} [MeasurableSpace α] (s : Finset ι) (μ : ι → Measure α)
    (h : ∀ i, IsFiniteMeasure (μ i)) : IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert a s ha ih => rw [Finset.sum_insert ha]; have := h a; infer_instance

/-- The product with a finite sum of finite measures. -/
theorem si_sum_prod {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) (h : ∀ i, IsFiniteMeasure (μ i)) (ν : Measure β)
    [SFinite ν] : (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have := si_sum_fin s μ h
    have := h a
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, ih]

/-- `(ω, y) ↦ ((ω, s), y)` is a measurable embedding. -/
theorem si_emb {Ω : Type*} [MeasurableSpace Ω] (s : ℝ) :
    MeasurableEmbedding fun p : Ω × (ℝ × ℝ) => ((p.1, s), p.2) :=
  (measurableEmbedding_prod_mk_right s).prodMap MeasurableEmbedding.id

/-- `(μ ⊗ δ_s) ⊗ ν` is the image of `μ ⊗ ν` under `(ω, y) ↦ ((ω, s), y)`. -/
theorem si_prod_dirac {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ν : Measure (ℝ × ℝ)) [SFinite ν] (s : ℝ) :
    (μ.prod (Measure.dirac s)).prod ν = (μ.prod ν).map fun p => ((p.1, s), p.2) := by
  rw [Measure.prod_dirac]
  have := Measure.map_prod_map μ ν (measurable_prodMk_right (y := s)) measurable_id
  rw [Measure.map_id] at this
  exact this

/-- The fundamental domain has finite measure. -/
theorem si_box_fin (N : ℕ) : IsFiniteMeasure (volume.restrict (torusBox N)) := by
  refine isFiniteMeasure_restrict.2 ?_
  rw [torusBox, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

variable (e : Experiment) (hν : IsProbabilityMeasure e.shift) {ng : ℕ} (gr : GridNodes ng)

/-- The centre average as an integral over the product of the grid law and the box. -/
theorem si_cAvg_eq (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (H : ℝ × ℝ → e.GridΩ ng → ℝ)
    (hH : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) =>
      {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2}.indicator (fun p => H p.2 p.1) p)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) :
    e.cAvg hν gr 𝒜 H = ((e.N : ℝ) ^ 2)⁻¹ *
      ∫ p, {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2}.indicator (fun p => H p.2 p.1) p
        ∂((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
  have := si_grid_fin e hν gr hmass
  have := si_box_fin e.N
  have : SFinite (e.gridLaw hν gr) := instSFiniteOfSigmaFinite
  have : SFinite (volume.restrict (torusBox e.N)) := instSFiniteOfSigmaFinite
  unfold Experiment.cAvg
  rw [integral_prod_symm _ hH]
  rfl

/-- The average of the step data is the grid sum of the centre averages at the nodes. -/
theorem si_avg_eq (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt m : ℕ) (Bs D Z : ℝ)
    (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ) (U : (e.GridΩ ng × ℝ) × (ℝ × ℝ) → ℝ)
    (hU : ∀ i, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => U ((p.1, clockTime gr i), p.2))
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).avg U =
      ∑ i ∈ Finset.range jt, clockStep gr i *
        e.cAvg hν gr 𝒜 fun y ω => U ((ω, clockTime gr i), y) := by
  have hfin := si_grid_fin e hν gr hmass
  have hbox := si_box_fin e.N
  set μ := e.gridLaw hν gr with hμ
  set ν := volume.restrict (torusBox e.N) with hνd
  have : SFinite μ := instSFiniteOfSigmaFinite
  have : SFinite ν := instSFiniteOfSigmaFinite
  set E : Set ((e.GridΩ ng × ℝ) × (ℝ × ℝ)) := {q | q.1.1 ∈ 𝒜 q.2} with hE
  have hEm : MeasurableSet E := by
    have : E = (fun q : (e.GridΩ ng × ℝ) × (ℝ × ℝ) => (q.2, q.1.1)) ⁻¹'
        {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} := rfl
    rw [this]
    exact (measurable_snd.prodMk (measurable_fst.comp measurable_fst)) h𝒜
  have hEi : ∀ i, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) =>
      {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2}.indicator
        (fun p => U ((p.1, clockTime gr i), p.2)) p) (μ.prod ν) := fun i => by
    refine (hU i).indicator ?_
    have : {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2} =
        (fun p : e.GridΩ ng × (ℝ × ℝ) => (p.2, p.1)) ⁻¹'
          {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1} := rfl
    rw [this]
    exact measurable_swap h𝒜
  have hcomp : ∀ i (p : e.GridΩ ng × (ℝ × ℝ)), E.indicator U ((p.1, clockTime gr i), p.2) =
      {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2}.indicator
        (fun p => U ((p.1, clockTime gr i), p.2)) p := fun i p => rfl
  unfold FSData.avg
  change ((e.N : ℝ) ^ 2)⁻¹ * ∫ q in E, U q ∂((∑ i ∈ Finset.range jt,
    ENNReal.ofReal (clockStep gr i) • μ.prod (Measure.dirac (clockTime gr i))).prod ν) = _
  rw [si_sum_prod _ _ (fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top) ν,
    ← integral_indicator hEm,
    integral_finsetSum_measure]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.prod_smul_left, integral_smul_measure, si_prod_dirac,
      (si_emb (clockTime gr i)).integral_map]
    simp only [hcomp i]
    rw [si_cAvg_eq e hν gr hmass 𝒜 _ (hEi i),
      ENNReal.toReal_ofReal (si_step_nonneg gr i), smul_eq_mul]
    ring
  · intro i _
    rw [Measure.prod_smul_left, si_prod_dirac]
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    rw [(si_emb (clockTime gr i)).integrable_map_iff]
    exact hEi i

/-- A measurable function bounded on the offsets `[0, Z]` of the slice of one time. -/
theorem si_slice (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) {Z : ℝ} (hZ : 0 ≤ Z)
    (f : e.GridΩ ng × (ℝ × ℝ) → ℝ → ℝ)
    (hf : Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => f p.1 p.2) (B : ℝ)
    (hB : ∀ p z, z ∈ Set.Icc 0 Z → |f p z| ≤ B) :
    (∀ z ∈ Set.Icc 0 Z, Integrable (fun p => f p z)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) ∧
    Integrable (fun p => ∫ z in (0 : ℝ)..Z, f p z)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) ∧
    IntervalIntegrable (fun z => e.cAvg hν gr 𝒜 (fun y ω => f (ω, y) z)) volume 0 Z ∧
    ∫ z in (0 : ℝ)..Z, e.cAvg hν gr 𝒜 (fun y ω => f (ω, y) z) =
      e.cAvg hν gr 𝒜 (fun y ω => ∫ z in (0 : ℝ)..Z, f (ω, y) z) := by
  have hfin := si_grid_fin e hν gr hmass
  have hbox := si_box_fin e.N
  set μ := e.gridLaw hν gr
  set ν := volume.restrict (torusBox e.N)
  have : SFinite μ := instSFiniteOfSigmaFinite
  have : SFinite ν := instSFiniteOfSigmaFinite
  set lam := volume.restrict (Set.Ioc (0 : ℝ) Z)
  have hlam : IsFiniteMeasure lam := isFiniteMeasure_restrict.2 (by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have : SFinite lam := instSFiniteOfSigmaFinite
  set E : Set (e.GridΩ ng × (ℝ × ℝ)) := {p | p.1 ∈ 𝒜 p.2}
  have hE : MeasurableSet E := measurable_swap h𝒜
  set f' : e.GridΩ ng × (ℝ × ℝ) → ℝ → ℝ := fun p z => if z ∈ Set.Icc 0 Z then f p z else 0
  have hm' : Measurable fun w : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => f' w.1 w.2 :=
    Measurable.ite (measurable_snd measurableSet_Icc) hf measurable_const
  have hB' : ∀ p z, |f' p z| ≤ max B 0 := fun p z => by
    simp only [f']
    split_ifs with hz
    · exact (hB p z hz).trans (le_max_left _ _)
    · simp
  have hint : ∀ z, Integrable (fun p => f' p z) (μ.prod ν) := fun z =>
    Integrable.of_bound (hm'.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (max B 0) (ae_of_all _ fun p => (Real.norm_eq_abs _).le.trans (hB' p z))
  have hI1 : ∀ z ∈ Set.Icc 0 Z, Integrable (fun p => f p z) (μ.prod ν) := fun z hz =>
    (hint z).congr (ae_of_all _ fun p => by simp only [f', ite_eq_left hz])
  have heq : ∀ p, ∫ z in (0 : ℝ)..Z, f p z = ∫ z, f' p z ∂lam := fun p => by
    rw [intervalIntegral.integral_of_le hZ]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    simp only [f', ite_eq_left (Set.Ioc_subset_Icc_self hz)]
  have hmeasI : Measurable fun p => ∫ z, f' p z ∂lam :=
    (hm'.stronglyMeasurable.integral_prod_right' (ν := lam)).measurable
  have hI2 : Integrable (fun p => ∫ z in (0 : ℝ)..Z, f p z) (μ.prod ν) := by
    simp_rw [heq]
    refine Integrable.of_bound hmeasI.aestronglyMeasurable (max B 0 * lam.real Set.univ)
      (ae_of_all _ fun p => ?_)
    refine (norm_integral_le_of_norm_le_const (C := max B 0) (ae_of_all _ fun z =>
      (Real.norm_eq_abs _).le.trans (hB' p z))).trans (le_of_eq ?_)
    ring
  set F : (e.GridΩ ng × (ℝ × ℝ)) × ℝ → ℝ := fun w => E.indicator (fun p => f' p w.2) w.1
  have hFm : Measurable F := by
    refine Measurable.ite (measurable_fst hE) hm' measurable_const
  have hFi : Integrable F ((μ.prod ν).prod lam) :=
    Integrable.of_bound hFm.aestronglyMeasurable (max B 0) (ae_of_all _ fun w => by
      simp only [F, Set.indicator]
      split_ifs
      · exact (Real.norm_eq_abs _).le.trans (hB' _ _)
      · simp)
  have hcz : ∀ z ∈ Set.Icc 0 Z, e.cAvg hν gr 𝒜 (fun y ω => f (ω, y) z) =
      ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, F (p, z) ∂(μ.prod ν) := fun z hz => by
    rw [si_cAvg_eq e hν gr hmass 𝒜 _ ((hI1 z hz).indicator hE)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [F, f', Set.indicator, ite_eq_left hz]
    rfl
  refine ⟨hI1, hI2, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hZ]
    have h1 : Integrable (fun z => ((e.N : ℝ) ^ 2)⁻¹ * ∫ p, F (p, z) ∂(μ.prod ν)) lam :=
      hFi.integral_prod_right.const_mul _
    refine (show IntegrableOn _ (Set.Ioc 0 Z) volume from h1).congr_fun
      (fun z hz => (hcz z (Set.Ioc_subset_Icc_self hz)).symm) measurableSet_Ioc
  · rw [intervalIntegral.integral_of_le hZ, setIntegral_congr_fun measurableSet_Ioc
      fun z hz => hcz z (Set.Ioc_subset_Icc_self hz), integral_const_mul,
      ← integral_integral_swap (f := fun p z => F (p, z)) hFi,
      si_cAvg_eq e hν gr hmass 𝒜 _ (hI2.indicator hE)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [F, Set.indicator]
    split_ifs with hp
    · exact (heq p).symm
    · simp

/-- Linearity and monotonicity of the centre average for integrands integrable on the product. -/
theorem si_cAvg_lin (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1})
    (H H' : ℝ × ℝ → e.GridΩ ng → ℝ)
    (hH : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))))
    (hH' : Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => H' p.2 p.1)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N)))) :
    e.cAvg hν gr 𝒜 (fun y ω => H y ω + H' y ω) = e.cAvg hν gr 𝒜 H + e.cAvg hν gr 𝒜 H' ∧
    ((∀ y ω, H y ω ≤ H' y ω) → e.cAvg hν gr 𝒜 H ≤ e.cAvg hν gr 𝒜 H') := by
  have hE : MeasurableSet {p : e.GridΩ ng × (ℝ × ℝ) | p.1 ∈ 𝒜 p.2} := measurable_swap h𝒜
  refine ⟨?_, fun hle => ?_⟩
  · rw [si_cAvg_eq e hν gr hmass 𝒜 _ ((hH.add hH').indicator hE), si_cAvg_eq e hν gr hmass 𝒜 _
      (hH.indicator hE), si_cAvg_eq e hν gr hmass 𝒜 _ (hH'.indicator hE), ← mul_add,
      ← integral_add (hH.indicator hE) (hH'.indicator hE)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [Set.indicator]
    split_ifs <;> simp
  · rw [si_cAvg_eq e hν gr hmass 𝒜 _ (hH.indicator hE), si_cAvg_eq e hν gr hmass 𝒜 _
      (hH'.indicator hE)]
    refine mul_le_mul_of_nonneg_left (integral_mono (hH.indicator hE) (hH'.indicator hE)
      fun p => ?_) (by positivity)
    simp only [Set.indicator]
    split_ifs
    · exact hle _ _
    · exact le_rfl

/-- The centre average of a constant multiple. -/
theorem si_cAvg_smul (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (c : ℝ)
    (H : ℝ × ℝ → e.GridΩ ng → ℝ) :
    e.cAvg hν gr 𝒜 (fun y ω => c * H y ω) = c * e.cAvg hν gr 𝒜 H := by
  unfold Experiment.cAvg
  have : ∀ y, (fun ω => (𝒜 y).indicator (fun ω => c * H y ω) ω) =
      fun ω => c * (𝒜 y).indicator (H y) ω := fun y => by
    funext ω; simp only [Set.indicator]; split_ifs <;> simp
  simp_rw [this, integral_const_mul]
  ring

/-- Centre averages of integrands that agree almost surely for every centre are equal. -/
theorem si_cAvg_congr (𝒜 : ℝ × ℝ → Set (e.GridΩ ng)) (H H' : ℝ × ℝ → e.GridΩ ng → ℝ)
    (h : ∀ y, ∀ᵐ ω ∂e.gridLaw hν gr, H y ω = H' y ω) :
    e.cAvg hν gr 𝒜 H = e.cAvg hν gr 𝒜 H' := by
  unfold Experiment.cAvg
  congr 2
  funext y
  refine integral_congr_ae ?_
  filter_upwards [h y] with ω hω
  simp only [Set.indicator, hω]

/-- The bracket of the step data as the offset integral of the grid integral, for integrands
measurable on every time slice and bounded on the offsets `[0, Z]`. -/
theorem si_brk (hmass : e.law Set.univ ≤ 1) (𝒜 : ℝ × ℝ → Set (e.GridΩ ng))
    (h𝒜 : MeasurableSet {p : (ℝ × ℝ) × e.GridΩ ng | p.2 ∈ 𝒜 p.1}) (jt m : ℕ) (Bs D : ℝ)
    {Z : ℝ} (hZ : 0 ≤ Z) (b₀ : ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (Φ : (e.GridΩ ng × ℝ) × (ℝ × ℝ) → ℝ → ℝ)
    (hΦ : ∀ s, Measurable fun p : (e.GridΩ ng × (ℝ × ℝ)) × ℝ => Φ ((p.1.1, s), p.1.2) p.2)
    (B : ℝ) (hB : ∀ q z, z ∈ Set.Icc 0 Z → |Φ q z| ≤ B) :
    (moveStep e hν gr 𝒜 jt m Bs D Z b₀ g).brk Φ =
      ∫ z in (0 : ℝ)..Z, e.cInt hν gr 𝒜 (fun k y ω => Φ ((ω, clockTime gr k), y) z) jt ∧
    IntervalIntegrable (fun z => e.cInt hν gr 𝒜 (fun k y ω => Φ ((ω, clockTime gr k), y) z) jt)
      volume 0 Z ∧
    ∀ s, ∀ z ∈ Set.Icc 0 Z, Integrable (fun p : e.GridΩ ng × (ℝ × ℝ) => Φ ((p.1, s), p.2) z)
      ((e.gridLaw hν gr).prod (volume.restrict (torusBox e.N))) := by
  have hs := fun s => si_slice e hν gr hmass 𝒜 h𝒜 hZ (fun p z => Φ ((p.1, s), p.2) z) (hΦ s) B
    fun p z hz => hB _ z hz
  have hII : ∀ i ∈ Finset.range jt, IntervalIntegrable (fun z => clockStep gr i *
      e.cAvg hν gr 𝒜 (fun y ω => Φ ((ω, clockTime gr i), y) z)) volume 0 Z :=
    fun i _ => (hs (clockTime gr i)).2.2.1.const_mul _
  refine ⟨?_, ?_, fun s => (hs s).1⟩
  · have h := si_avg_eq e hν gr hmass 𝒜 h𝒜 jt m Bs D Z b₀ g
      (fun q => ∫ z in (0 : ℝ)..Z, Φ q z) fun i => (hs (clockTime gr i)).2.1
    unfold FSData.brk
    refine h.trans ?_
    unfold Experiment.cInt
    rw [intervalIntegral.integral_finsetSum hII]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, (hs (clockTime gr i)).2.2.2]
  · unfold Experiment.cInt
    have := IntervalIntegrable.sum (Finset.range jt) fun i hi => hII i hi
    refine this.congr fun z _ => ?_
    simp only [Finset.sum_apply]

end SiAvg


section Kernel

theorem si_box_meas (N : ℕ) : MeasurableSet (torusBox N) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem si_box_sub (N : ℕ) :
    torusBox N ⊆ Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ) :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

/-- The closed square `[0, N]²` containing the torus box is compact. -/
theorem si_cpt (N : ℕ) : IsCompact (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) :=
  isCompact_Icc.prod isCompact_Icc

theorem si_box_lt (N : ℕ) : volume (torusBox N) < ⊤ :=
  lt_of_le_of_lt (measure_mono (si_box_sub N)) (si_cpt N).measure_lt_top

theorem si_intOn_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    (hA : μ A < ⊤) {f : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    IntegrableOn f A μ := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA.ne
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hB x))

theorem si_int1 (N : ℕ) {ψ u : ℝ × ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (hu : Continuous u) :
    IntegrableOn (fun x => ψ x * u x) (torusBox N) :=
  IntegrableOn.mul_continuousOn_of_subset (si_intOn_bdd (si_box_lt N) hψ hB) hu.continuousOn
    (si_box_meas N) (si_cpt N) (si_box_sub N)

theorem si_chordVec_cont (N : ℕ) : Continuous (chordVec N) := by
  unfold chordVec
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun ν => ?_
  refine continuous_const.mul ?_
  fin_cases ν
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)
  · exact Real.continuous_cos.comp (by fun_prop)
  · exact Real.continuous_sin.comp (by fun_prop)

theorem si_lam_cont (N : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => sphereLam N s p.1 p.2 := by
  unfold sphereLam lamRaw
  have := si_chordVec_cont N
  refine continuous_const.mul (continuous_const.div (by fun_prop) fun q => ?_)
  have : 0 < 1 + ‖chordVec N q.1 - chordVec N q.2‖ ^ 2 / s ^ 2 := by positivity
  positivity

theorem si_param (N : ℕ) {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] {f : X → ℝ × ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => ∫ y in torusBox N, f x y := by
  have hae : torusBox N =ᵐ[volume] (Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ)) := by
    rw [torusBox, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ico_ae_eq_Icc Ico_ae_eq_Icc
  have h : (fun x => ∫ y in torusBox N, f x y) =
      fun x => ∫ y in Set.Icc 0 (N : ℝ) ×ˢ Set.Icc 0 (N : ℝ), f x y := by
    funext x
    exact setIntegral_congr_set hae
  rw [h]
  exact continuous_parametric_integral_of_continuous hf (si_cpt N)

theorem si_kerP_cont (N : ℕ) (n : ℕ) :
    Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => kerP N n p.1 p.2 := by
  induction n with
  | zero => exact si_lam_cont N one_pos
  | succ n ih =>
    change Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2
    refine si_param N
      (f := fun (p : (ℝ × ℝ) × (ℝ × ℝ)) y => sphereLam N (2 ^ (n + 1)) p.1 y * kerP N n y p.2) ?_
    have h1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        sphereLam N (2 ^ (n + 1)) q.1.1 q.2 := by
      have := (si_lam_cont N (s := 2 ^ (n + 1)) (by positivity)).comp
        (continuous_fst.fst.prodMk continuous_snd :
          Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.1.1, q.2))
      simpa only [Function.comp_def] using this
    have h2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => kerP N n q.2 q.1.2 := by
      have := ih.comp (continuous_snd.prodMk continuous_fst.snd :
        Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => (q.2, q.1.2))
      simpa only [Function.comp_def] using this
    exact h1.mul h2

theorem si_kerP_cont1 (N n : ℕ) (x : ℝ × ℝ) : Continuous fun z => kerP N n z x :=
  (si_kerP_cont N n).comp (continuous_id.prodMk continuous_const)

theorem si_kerP_nonneg (N : ℕ) [NeZero N] (n : ℕ) (x z : ℝ × ℝ) :
    0 ≤ kerP N n x z := by
  induction n generalizing x z with
  | zero => exact (sphereLam_pos N one_pos x z).le
  | succ n ih =>
    change 0 ≤ ∫ y in torusBox N, sphereLam N (2 ^ (n + 1)) x y * kerP N n y z
    exact setIntegral_nonneg (si_box_meas N) fun y _ =>
      mul_nonneg (sphereLam_pos N (by positivity) x y).le (ih y z)

theorem si_kerP_left (N : ℕ) [NeZero N] (n : ℕ) (z : ℝ × ℝ) :
    ∫ x in torusBox N, kerP N n x z = 1 := by
  induction n generalizing z with
  | zero => exact sphereLam_integral N one_pos z
  | succ n ih =>
    have hR : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    change ∫ x in torusBox N, ∫ y in torusBox N,
      sphereLam N (2 ^ (n + 1)) x y * kerP N n y z = 1
    have hc : Continuous (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) :=
      (si_lam_cont N hR).mul ((si_kerP_cont1 N n z).comp continuous_snd)
    have hi : IntegrableOn (Function.uncurry fun x y =>
        sphereLam N (2 ^ (n + 1)) x y * kerP N n y z) (torusBox N ×ˢ torusBox N) :=
      (hc.continuousOn.integrableOn_compact ((si_cpt N).prod (si_cpt N))).mono_set
        (Set.prod_mono (si_box_sub N) (si_box_sub N))
    rw [integral_integral_swap (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hi)]
    simp only [integral_mul_const, sphereLam_integral N hR, one_mul]
    exact ih z

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
theorem si_G_meas (hg : TorusDensity N C₀ L g) (n : ℕ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => gKer N n g p.1 p.2 := by
  cases n with
  | zero => exact hg.meas.comp (measurable_fst.sub measurable_snd)
  | succ n =>
    have hF : Measurable fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
        g (q.1.1 - q.2) * kerP N n q.2 q.1.2 :=
      (hg.meas.comp (measurable_fst.fst.sub measurable_snd)).mul
        ((si_kerP_cont N n).measurable.comp (measurable_snd.prodMk measurable_fst.snd))
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (torusBox N))).measurable

theorem si_G_bound (hg : TorusDensity N C₀ L g) (n : ℕ) (y x : ℝ × ℝ) :
    0 ≤ gKer N n g y x ∧ gKer N n g y x ≤ C₀ / L ^ 2 := by
  cases n with
  | zero => exact ⟨hg.nonneg _, hg.le _⟩
  | succ n =>
    change 0 ≤ ∫ z in torusBox N, g (y - z) * kerP N n z x ∧
      ∫ z in torusBox N, g (y - z) * kerP N n z x ≤ C₀ / L ^ 2
    refine ⟨setIntegral_nonneg (si_box_meas N) fun z _ =>
      mul_nonneg (hg.nonneg _) (si_kerP_nonneg N n z x), ?_⟩
    have hPi : IntegrableOn (fun z => kerP N n z x) (torusBox N) :=
      ((si_kerP_cont1 N n x).continuousOn.integrableOn_compact (si_cpt N)).mono_set
        (si_box_sub N)
    have hgb : ∀ z, |g (y - z)| ≤ C₀ / L ^ 2 := fun z => by
      rw [abs_of_nonneg (hg.nonneg _)]; exact hg.le _
    calc ∫ z in torusBox N, g (y - z) * kerP N n z x
        ≤ ∫ z in torusBox N, C₀ / L ^ 2 * kerP N n z x := by
          refine setIntegral_mono_on (si_int1 N (hg.meas.comp
            (measurable_const.sub measurable_id)) hgb (si_kerP_cont1 N n x))
            (Integrable.const_mul hPi _) (si_box_meas N) fun z _ =>
            mul_le_mul_of_nonneg_right (hg.le _) (si_kerP_nonneg N n z x)
      _ = C₀ / L ^ 2 := by rw [integral_const_mul, si_kerP_left, mul_one]

theorem si_G_int (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : IntegrableOn (fun x => gKer N n g y x * u x) (torusBox N) :=
  si_int1 N (ψ := fun x => gKer N n g y x)
    ((si_G_meas hg n).comp (measurable_const.prodMk measurable_id))
    (fun x => by rw [abs_of_nonneg (si_G_bound hg n y x).1]; exact (si_G_bound hg n y x).2) hu

end Kernel


section Test

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

omit [NeZero N] in
theorem si_test_cont (R : ℝ) (i : Site N) : Continuous fun x => sphereTest N R x i := by
  unfold sphereTest stereo
  have hc := si_chordVec_cont N
  have h2 : Continuous fun x => fun k : Fin 5 =>
      if h : (k : ℕ) < 4 then 2 * (WithLp.ofLp (R⁻¹ • (siteVec N i - chordVec N x))) ⟨k, h⟩
      else 1 - ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2 := by
    refine continuous_pi fun k => ?_
    by_cases hk : (k : ℕ) < 4
    · simp only [hk, dite_true]
      fun_prop
    · simp only [hk, dite_false]
      fun_prop
  have h1 : Continuous fun x =>
      sphereC N R / (1 + ‖R⁻¹ • (siteVec N i - chordVec N x)‖ ^ 2) :=
    continuous_const.div (by fun_prop) fun x => by positivity
  exact h1.smul ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp h2)

omit [NeZero N] in
theorem si_cplx_cont (i : Site N) :
    Continuous fun f : Site N → EuclideanSpace ℝ (Fin 5) => fsCplx f i := by
  unfold fsCplx
  fun_prop

omit [NeZero N] in
theorem si_F_cont (R : ℝ) (i : Site N) :
    Continuous fun x => fsCplx (sphereTest N R x) i :=
  (si_cplx_cont i).comp (continuous_pi fun l => si_test_cont R l)

theorem si_testVar_cont {X : Type*} [TopologicalSpace X] (S : Matrix (Site N) (Site N) ℂ)
    {F : X → Site N → EuclideanSpace ℂ (Fin 5)} (hF : ∀ l, Continuous fun x => F x l)
    (i k : Site N) : Continuous fun x => testVar S (F x) i k := by
  unfold testVar
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

theorem si_testVar_meas {α : Type*} [MeasurableSpace α]
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ a b, Measurable fun p => S p a b)
    {F : α → Site N → EuclideanSpace ℂ (Fin 5)} (hF : ∀ l, Measurable fun p => F p l)
    (i k : Site N) : Measurable fun p => testVar (S p) (F p) i k := by
  unfold testVar
  by_cases h : i = k
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    fun_prop

theorem si_tA_nonneg (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} (hΦ : ∀ f, 0 ≤ Φ f) : 0 ≤ testAt N n g y Φ :=
  setIntegral_nonneg (si_box_meas N) fun x _ => mul_nonneg (si_G_bound hg n y x).1 (hΦ _)

theorem si_tA_const_mul (n : ℕ) (y : ℝ × ℝ) (c : ℝ)
    (Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ) :
    testAt N n g y (fun f => c * Φ f) = c * testAt N n g y Φ := by
  unfold testAt
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

theorem si_tA_sum (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ) {α : Type*}
    (s : Finset α) (Φ : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ)
    (hc : ∀ a ∈ s, Continuous fun x => Φ a (sphereTest N (2 ^ n) x)) :
    testAt N n g y (fun f => ∑ a ∈ s, Φ a f) = ∑ a ∈ s, testAt N n g y (Φ a) := by
  unfold testAt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun a ha => si_G_int hg n y (hc a ha)

theorem si_tA_mono (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ Ψ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hΦ : Continuous fun x => Φ (sphereTest N (2 ^ n) x))
    (hΨ : Continuous fun x => Ψ (sphereTest N (2 ^ n) x))
    (h : ∀ x, Φ (sphereTest N (2 ^ n) x) ≤ Ψ (sphereTest N (2 ^ n) x)) :
    testAt N n g y Φ ≤ testAt N n g y Ψ := by
  unfold testAt
  exact integral_mono (si_G_int hg n y hΦ) (si_G_int hg n y hΨ)
    fun x => mul_le_mul_of_nonneg_left (h x) (si_G_bound hg n y x).1

theorem si_tA_bd (hg : TorusDensity N C₀ L g) (n : ℕ) (y : ℝ × ℝ)
    {Φ : (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ} {B : ℝ}
    (hB : ∀ x, |Φ (sphereTest N (2 ^ n) x)| ≤ B) :
    |testAt N n g y Φ| ≤ C₀ / L ^ 2 * (volume.real (torusBox N) * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hGM : 0 ≤ C₀ / L ^ 2 := (si_G_bound hg n y 0).1.trans (si_G_bound hg n y 0).2
  unfold testAt
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := C₀ / L ^ 2 * B) (si_box_lt N)
    fun x _ => ?_).trans (le_of_eq (by ring))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (si_G_bound hg n y x).1]
  exact mul_le_mul (si_G_bound hg n y x).2 (hB x) (abs_nonneg _) hGM

theorem si_tA_meas (hg : TorusDensity N C₀ L g) (n : ℕ) {α : Type*}
    [MeasurableSpace α] {y : α → ℝ × ℝ} (hy : Measurable y)
    {F : α → (Site N → EuclideanSpace ℝ (Fin 5)) → ℝ}
    (hF : Measurable fun v : α × (ℝ × ℝ) => F v.1 (sphereTest N (2 ^ n) v.2)) :
    Measurable fun a => testAt N n g (y a) (F a) := by
  have hH : Measurable fun w : α × (ℝ × ℝ) => gKer N n g (y w.1) w.2 *
      F w.1 (sphereTest N (2 ^ n) w.2) :=
    ((si_G_meas hg n).comp ((hy.comp measurable_fst).prodMk measurable_snd)).mul hF
  exact (hH.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (torusBox N))).measurable

end Test


section Entries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem si_W_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatW S i k := by
  unfold scatW
  positivity

theorem si_W_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i k : ι) :
    scatW S i k ≤ 4 := by
  unfold scatW
  have h1 : ‖(S - 1) i k‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    have h2 := entry_norm_bound_of_unitary hS i k
    have h3 : ‖(1 : Matrix ι ι ℂ) i k‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    linarith
  nlinarith [norm_nonneg ((S - 1) i k)]

omit [Fintype ι] in
theorem si_W_symm {S : Matrix ι ι ℂ} (hT : Sᵀ = S) (i k : ι) :
    scatW S i k = scatW S k i := by
  unfold scatW
  have h : S i k = S k i := by
    have := congrFun (congrFun hT k) i
    simpa [Matrix.transpose_apply] using this
  rw [Matrix.sub_apply, Matrix.sub_apply, h]
  by_cases hik : i = k
  · subst hik; rfl
  · rw [Matrix.one_apply_ne hik, Matrix.one_apply_ne (Ne.symm hik)]

theorem si_alpha_nonneg (S : Matrix ι ι ℂ) (i : ι) : 0 ≤ scatAlpha S i :=
  Finset.sum_nonneg fun k _ => si_W_nonneg S i k

theorem si_alpha_le {S : Matrix ι ι ℂ} (hS : S ∈ unitaryGroup ι ℂ) (i : ι) :
    scatAlpha S i ≤ Fintype.card ι * 4 := by
  unfold scatAlpha
  have := Finset.sum_le_card_nsmul Finset.univ (fun k => scatW S i k) 4
    fun k _ => si_W_le hS i k
  rw [nsmul_eq_mul, Finset.card_univ] at this
  exact this

theorem si_W_le_alpha (S : Matrix ι ι ℂ) (i k : ι) : scatW S i k ≤ scatAlpha S i :=
  Finset.single_le_sum (fun l _ => si_W_nonneg S i l) (Finset.mem_univ k)

theorem si_P_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ scatP S i k :=
  div_nonneg (si_W_nonneg S i k) (si_alpha_nonneg S i)

theorem si_sumP_le (S : Matrix ι ι ℂ) (i : ι) : ∑ k, scatP S i k ≤ 1 := by
  unfold scatP
  rw [← Finset.sum_div]
  exact div_self_le_one _

theorem si_P_le_one (S : Matrix ι ι ℂ) (i k : ι) : scatP S i k ≤ 1 :=
  div_le_one_of_le₀ (si_W_le_alpha S i k) (si_alpha_nonneg S i)

theorem si_W_eq (S : Matrix ι ι ℂ) (i k : ι) :
    scatW S i k = scatAlpha S i * scatP S i k := by
  unfold scatP
  by_cases h : scatAlpha S i = 0
  · rw [h, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => si_W_nonneg S i k).1 h k
      (Finset.mem_univ _)
  · field_simp

omit [Fintype ι] in
theorem si_S_sq (S : Matrix ι ι ℂ) {k l : ι} (h : k ≠ l) :
    ‖S k l‖ ^ 2 = scatW S k l := by
  rw [scatW, Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero]

theorem si_wQ_nonneg (S : Matrix ι ι ℂ) (i k : ι) : 0 ≤ wQ (scatW S) i k := by
  unfold wQ wAlpha
  exact div_nonneg (si_W_nonneg S i k) (mul_nonneg (Finset.sum_nonneg fun l _ =>
    si_W_nonneg S i l) (Finset.sum_nonneg fun l _ => si_W_nonneg S k l))

theorem si_wH_bd (S : Matrix ι ι ℂ) (i k : ι) :
    0 ≤ wH (scatW S) i k ∧ wH (scatW S) i k ≤ 1 := by
  have hq := si_wQ_nonneg S i k
  unfold wH
  exact ⟨div_nonneg hq (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

end Entries

section SiVar

variable {N : ℕ} [NeZero N] {C₀ L : ℝ} {g : ℝ × ℝ → ℝ}

theorem si_sum_bd {ι : Type*} [Fintype ι] (s : Finset ι) {f : ι → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ a ∈ s, 0 ≤ f a ∧ f a ≤ M) :
    0 ≤ ∑ a ∈ s, f a ∧ ∑ a ∈ s, f a ≤ Fintype.card ι * M := by
  refine ⟨Finset.sum_nonneg fun a ha => (h a ha).1,
    (Finset.sum_le_card_nsmul s f M fun a ha => (h a ha).2).trans ?_⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hM

/-- Products of bounded nonnegative reals are bounded by the product of the bounds. -/
theorem si_mul_bd {a b A B : ℝ} (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
    0 ≤ a * b ∧ a * b ≤ A * B :=
  ⟨mul_nonneg ha.1 hb.1, mul_le_mul ha.2 hb.2 hb.1 (ha.1.trans ha.2)⟩

omit [NeZero N] in
theorem si_cplx_norm (f : Site N → EuclideanSpace ℝ (Fin 5)) (a : Site N) :
    ‖fsCplx f a‖ = ‖f a‖ := by
  have h : ‖fsCplx f a‖ ^ 2 = ‖f a‖ ^ 2 := by
    simp only [fsCplx, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem si_tv_bd {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ} (hf : ∀ l, ‖f l‖ ≤ c) (i k : Site N) :
    ‖testVar S (fsCplx f) i k‖ ≤ (Fintype.card (Site N) + 1) * c := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf i)
  unfold testVar
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ l, (S i l * star (S k l)) • fsCplx f l‖ ≤ Fintype.card (Site N) * c := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => ‖(S i l * star (S k l)) • fsCplx f l‖) c fun l _ => by
        rw [norm_smul, norm_mul, norm_star, si_cplx_norm]
        have h2 := mul_le_mul (entry_norm_bound_of_unitary hS i l)
          (entry_norm_bound_of_unitary hS k l) (norm_nonneg _) zero_le_one
        calc ‖S i l‖ * ‖S k l‖ * ‖f l‖ ≤ 1 * 1 * c :=
              mul_le_mul h2 (hf l) (norm_nonneg _) (by norm_num)
          _ = c := by ring
    rwa [nsmul_eq_mul, Finset.card_univ] at this
  have h2 : ‖(if i = k then fsCplx f i else 0)‖ ≤ c := by
    split_ifs
    · rw [si_cplx_norm]; exact hf i
    · rw [norm_zero]; exact hc
  linarith

theorem si_diag_bd {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) {f : Site N → EuclideanSpace ℝ (Fin 5)} {c : ℝ}
    (hf : ∀ l, ‖f l‖ ≤ c) (i : Site N) :
    ‖testVar S (fsCplx f) i i‖ ≤ 2 * c * scatAlpha S i := by
  have hrow : ∑ l, S i l * star (S i l) = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h
  have e : testVar S (fsCplx f) i i =
      ∑ l, (S i l * star (S i l)) • (fsCplx f l - fsCplx f i) := by
    simp only [testVar, ite_true, smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, hrow, one_smul]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  unfold scatAlpha
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases h : i = l
  · subst h
    simp only [sub_self, smul_zero, norm_zero]
    exact mul_nonneg (by linarith [(norm_nonneg _).trans (hf i)]) (si_W_nonneg _ _ _)
  · rw [norm_smul, norm_mul, norm_star, ← sq, si_S_sq S h]
    have : ‖fsCplx f l - fsCplx f i‖ ≤ 2 * c := (norm_sub_le _ _).trans
      (by rw [si_cplx_norm, si_cplx_norm]; linarith [hf l, hf i])
    nlinarith [si_W_nonneg S i l]

theorem si_Zint {α : Type*} [MeasurableSpace α] (hg : TorusDensity N C₀ L g) (m : ℕ)
    {S : α → Matrix (Site N) (Site N) ℂ} (hS : ∀ a b, Measurable fun p => S p a b)
    (hU : ∀ p, S p ∈ unitaryGroup (Site N) ℂ) {χ : α → Site N → ℝ}
    (hχ : ∀ i, Measurable fun p => χ p i) (hχ1 : ∀ p i, 0 ≤ χ p i ∧ χ p i ≤ 1)
    {y : α → ℝ × ℝ} (hy : Measurable y) :
    Measurable (fun p => testAt N m g (y p) (fun f => fsVar (S p) (χ p) (vecYsq (S p) f))) ∧
    ∃ B, ∀ p, 0 ≤ testAt N m g (y p) (fun f => fsVar (S p) (χ p) (vecYsq (S p) f)) ∧
      testAt N m g (y p) (fun f => fsVar (S p) (χ p) (vecYsq (S p) f)) ≤ B := by
  set c := |sphereC N (2 ^ m)|
  set n := (Fintype.card (Site N) : ℝ) with hn'
  have hX : ∀ x l, ‖sphereTest N (2 ^ m) x l‖ ≤ c := fun x l =>
    (sphere_norm_stereo _ _ _ _).le
  have hY2 : ∀ p x i k, 0 ≤ vecYsq (S p) (sphereTest N (2 ^ m) x) i k ∧
      vecYsq (S p) (sphereTest N (2 ^ m) x) i k ≤ ((n + 1) * c) ^ 2 := by
    intro p x i k
    rw [← testVar_norm_sq]
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (si_tv_bd (hU p) (hX x) i k) 2⟩
  set BV := n * (4 * c ^ 2 * (n * 4)) + n * (n * (1 * 1 * ((n + 1) * c) ^ 2)) +
    n * (n * (n * (1 * (n * 4) * 1 * 1 * ((n + 1) * c) ^ 2))) with hBV
  have hfs : ∀ p x, 0 ≤ fsVar (S p) (χ p) (vecYsq (S p) (sphereTest N (2 ^ m) x)) ∧
      fsVar (S p) (χ p) (vecYsq (S p) (sphereTest N (2 ^ m) x)) ≤ BV := by
    intro p x
    have hS' := hU p
    have t1 := si_sum_bd (Finset.univ : Finset (Site N)) (M := 4 * c ^ 2 * (n * 4))
      (by positivity) fun i _ =>
      (show 0 ≤ χ p i * vecYsq (S p) (sphereTest N (2 ^ m) x) i i / scatAlpha (S p) i ∧
          χ p i * vecYsq (S p) (sphereTest N (2 ^ m) x) i i / scatAlpha (S p) i ≤
            4 * c ^ 2 * (n * 4) from by
        have hc := hχ1 p i
        have hα := si_alpha_nonneg (S p) i
        have hY0 := (hY2 p x i i).1
        refine ⟨div_nonneg (mul_nonneg hc.1 hY0) hα, ?_⟩
        rcases hα.eq_or_lt with h | h
        · rw [← h, div_zero]; positivity
        · rw [div_le_iff₀ h]
          have hd : vecYsq (S p) (sphereTest N (2 ^ m) x) i i ≤
              (2 * c * scatAlpha (S p) i) ^ 2 := by
            rw [← testVar_norm_sq]
            exact pow_le_pow_left₀ (norm_nonneg _) (si_diag_bd hS' (hX x) i) 2
          have hαl : scatAlpha (S p) i ≤ n * 4 := si_alpha_le hS' i
          have e : (2 * c * scatAlpha (S p) i) ^ 2 = 4 * c ^ 2 * scatAlpha (S p) i *
              scatAlpha (S p) i := by ring
          rw [e] at hd
          have h1 : χ p i * vecYsq (S p) (sphereTest N (2 ^ m) x) i i ≤
              vecYsq (S p) (sphereTest N (2 ^ m) x) i i := by nlinarith
          have h2 : 4 * c ^ 2 * scatAlpha (S p) i ≤ 4 * c ^ 2 * (n * 4) :=
            mul_le_mul_of_nonneg_left hαl (by positivity)
          nlinarith)
    have t2 := si_sum_bd (Finset.univ : Finset (Site N)) (by positivity) fun i _ =>
      si_sum_bd (Finset.univ : Finset (Site N)) (by positivity) fun j _ =>
        si_mul_bd (si_mul_bd ⟨le_max_of_le_left (hχ1 p i).1,
          max_le (hχ1 p i).2 (hχ1 p j).2⟩ (si_wH_bd (S p) i j)) (hY2 p x i j)
    have t3 := si_sum_bd (Finset.univ : Finset (Site N)) (by positivity) fun i _ =>
      si_sum_bd (Finset.univ : Finset (Site N)) (by positivity) fun j _ =>
        si_sum_bd (Finset.univ : Finset (Site N)) (by positivity) fun k _ =>
          si_mul_bd (si_mul_bd (si_mul_bd (si_mul_bd (hχ1 p j)
            ⟨si_alpha_nonneg (S p) j, si_alpha_le hS' j⟩) (si_wH_bd (S p) i j))
            (si_wH_bd (S p) j k)) (hY2 p x i k)
    rw [← hn'] at t1 t2 t3
    unfold fsVar
    exact ⟨by linarith [t1.1, t2.1, t3.1], by rw [hBV]; linarith [t1.2, t2.2, t3.2]⟩
  refine ⟨?_, C₀ / L ^ 2 * (volume.real (torusBox N) * BV), fun p => ⟨?_, ?_⟩⟩
  · refine si_tA_meas hg m hy (F := fun p f => fsVar (S p) (χ p) (vecYsq (S p) f)) ?_
    have hS2 : ∀ a b, Measurable fun v : α × (ℝ × ℝ) => S v.1 a b :=
      fun a b => (hS a b).comp measurable_fst
    have hF : ∀ l, Measurable fun v : α × (ℝ × ℝ) => fsCplx (sphereTest N (2 ^ m) v.2) l :=
      fun l => (si_F_cont _ l).measurable.comp measurable_snd
    have hY := si_testVar_meas hS2 hF
    have hχ2 : ∀ i, Measurable fun v : α × (ℝ × ℝ) => χ v.1 i := fun i => (hχ i).comp measurable_fst
    have hα : ∀ i, Measurable fun v : α × (ℝ × ℝ) => scatAlpha (S v.1) i :=
      fun i => Finset.measurable_sum _ fun k _ => by
        unfold scatW; simp only [Matrix.sub_apply]
        exact ((hS2 i k).sub measurable_const).norm.pow_const 2
    have hw : ∀ i k, Measurable fun v : α × (ℝ × ℝ) => wH (scatW (S v.1)) i k := fun i k => by
      have hW : ∀ a c, Measurable fun v : α × (ℝ × ℝ) => scatW (S v.1) a c := fun a c => by
        unfold scatW; simp only [Matrix.sub_apply]
        exact ((hS2 a c).sub measurable_const).norm.pow_const 2
      have : Measurable fun v : α × (ℝ × ℝ) => wQ (scatW (S v.1)) i k := by
        unfold wQ wAlpha; fun_prop
      unfold wH; fun_prop
    unfold fsVar
    simp_rw [← testVar_norm_sq]
    fun_prop
  · exact setIntegral_nonneg (si_box_meas _) fun x _ =>
      mul_nonneg (si_G_bound hg _ _ _).1 (hfs p x).1
  · exact (le_abs_self _).trans (si_tA_bd hg m (y p) fun x => by
      rw [abs_of_nonneg (hfs p x).1]; exact (hfs p x).2)

end SiVar

/-! ### Measurability of the resolvent and of the integrand of (41.9) -/

section SiMeas

variable {α : Type*} [MeasurableSpace α]

/-- The determinant of a matrix with measurable entries is measurable. -/
theorem si_meas_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) : Measurable fun t => (M t).det := by
  simp only [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  refine Measurable.mul measurable_const ?_
  exact Finset.measurable_prod _ fun i _ => hM _ _

/-- The inverse of a matrix with measurable entries has measurable entries. -/
theorem si_meas_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℂ)
    (hM : ∀ i j, Measurable fun t => M t i j) (i j : ι) : Measurable fun t => (M t)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine Measurable.mul (si_meas_det M hM).inv ?_
  simp only [Matrix.adjugate_apply]
  refine si_meas_det _ fun a b => ?_
  by_cases h : a = j
  · simp [Matrix.updateRow_apply, h]
  · simp only [Matrix.updateRow_apply, h, ite_false]
    exact hM a b

/-- The resolvent of the experiment is entrywise measurable in the sample and the shifts. -/
theorem si_resolvent_meas (e : Experiment) (A : Finset (Fin e.m)) (i j : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.resolvent p.1 A p.2 i j := by
  have hH : ∀ i j, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab) i j := by
    intro i j
    simp only [physHam, torusHam, Matrix.add_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      refine (measurable_const.add ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_fst))).add (Finset.measurable_sum _ fun k _ => ?_)
      simp only [Function.comp_apply]
      by_cases hc : (i, k) ∈ e.closed A
      · simp only [hc, ite_true]
        exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
          ((measurable_pi_apply (e.lab (i, k))).comp measurable_snd)
      · simp only [hc, ite_false]
        exact measurable_const
    · simp only [h, ite_false]
      exact measurable_const
  have ha : ∀ x, Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.absorb p.1 A x := fun x => by
    simp only [Experiment.absorb, physAbsorb]
    exact ((measurable_pi_apply x).comp (measurable_snd.comp measurable_fst)).mul measurable_const
  have hA : ∀ i j, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      scatArg (physHam (torusHam e.N p.1.1) p.1.2 (e.closed A) (p.2 ∘ e.lab)) (e.absorb p.1 A)
        e.cc.E 0 i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]
      have := hH i i
      have := ha i
      fun_prop
    · simp only [scatArg, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, smul_eq_mul]
      have := hH i j
      fun_prop
  unfold Experiment.resolvent
  simp only [scatResolvent_eq]
  exact si_meas_inv _ hA i j

/-- The site energies of the state are measurable. -/
theorem si_site_meas (e : Experiment) (A : Finset (Fin e.m)) (i : Site e.N) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) => siteEnergy (e.state p.1 A p.2) i := by
  unfold siteEnergy scatW
  simp only [Matrix.sub_apply]
  exact Finset.measurable_sum _ fun j _ =>
    (((e.state_measurable A i j).sub measurable_const).norm.pow_const 2).mul measurable_const

/-- The integrand of (41.9) is measurable. -/
theorem si_F_meas (e : Experiment) [SFinite e.shift] (A : Finset (Fin e.m)) (κc q : ℝ) :
    Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := by
  refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ (si_site_meas e A i)
  have hμ : Measurable fun p : e.Sample × (Fin e.m → ℝ) => e.copyMean p.1 A p.2 i := by
    unfold Experiment.copyMean
    split_ifs
    · refine (Anderson2D.Comparison.angularTorus_closeMean_meas e.shift _).comp ?_
      exact measurable_const.add (measurable_const.mul
        ((e.state_measurable A i i).sub measurable_const))
    · exact measurable_const
  refine hμ.norm.add (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_le (measurable_const.mul (si_resolvent_meas e A i i).norm)
    measurable_const

end SiMeas

/-! ### Bounds at one sample -/

section SiPt

variable {N : ℕ} [NeZero N]

/-- The site energies are nonnegative. -/
theorem si_site_nonneg (S : Matrix (Site N) (Site N) ℂ) (i : Site N) :
    0 ≤ siteEnergy S i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
    (le_trans (by positivity) (chordSq_ge_torusDist i j))

/-- Each row of a unitary matrix has unit norm. -/
theorem si_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ∑ j, ‖S i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hS) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 : ∀ j, S i j * star (S i j) = ((‖S i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  simp only [h1] at h
  exact_mod_cast h

/-- The diagonal entries of a unitary matrix have norm at most one. -/
theorem si_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
    (hS : S ∈ unitaryGroup ι ℂ) (i : ι) : ‖S i i‖ ≤ 1 := by
  have hrow := si_row_sum hS i
  have h : ‖S i i‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (S i i)]

/-- `d_i ≤ (16N²/π²)(1 − Re S_ii)` for unitary `S`. -/
theorem si_site_le {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (i : Site N) :
    siteEnergy S i ≤ 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
  have hrow := si_row_sum hS i
  have hterm : ∀ j, ‖(S - 1) i j‖ ^ 2 =
      ‖S i j‖ ^ 2 - 2 * (if i = j then (S i j).re else 0) + (if i = j then 1 else 0) := by
    intro j
    rw [Matrix.sub_apply, Matrix.one_apply, Complex.sq_norm, Complex.sq_norm]
    by_cases h : i = j
    · simp only [h, ite_true, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im]
      ring
    · simp [h]
  have hsum : ∑ j, ‖(S - 1) i j‖ ^ 2 = 2 * (1 - (S i i).re) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hrow]
    ring
  calc siteEnergy S i ≤ ∑ j, ‖(S - 1) i j‖ ^ 2 * (8 * (N : ℝ) ^ 2 / Real.pi ^ 2) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (chordSq_le_diam i j)
          (sq_nonneg _)
    _ = 16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - (S i i).re) := by
        rw [← Finset.sum_mul, hsum]; ring

/-- `|μ_i| d_i ≤ 16N²/(π² p(1 − p))` for the copy reflection `1 + p(S_ii − 1)` of a unitary
`S`, `0 < p < 1`. -/
theorem si_mean_site_le {S : Matrix (Site N) (Site N) ℂ}
    (hS : S ∈ unitaryGroup (Site N) ℂ) (i : Site N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β) :
    ‖closeMean ν β (1 + (p : ℂ) * (S - 1) i i)‖ * siteEnergy S i ≤
      16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
  have hd := si_site_le hS i
  have hd0 := si_site_nonneg S i
  have hs := si_diag_le hS i
  set s := S i i with hsdef
  have hR : 0 < 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
    have : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    positivity
  have hre : s.re ≤ 1 := (Complex.re_le_norm s).trans hs
  rcases eq_or_lt_of_le hre with heq | hlt
  · have : siteEnergy S i = 0 :=
      le_antisymm (by rw [heq, sub_self, mul_zero] at hd; exact hd) hd0
    rw [this, mul_zero]
    exact hR.le
  set b : ℂ := 1 + (p : ℂ) * (S - 1) i i with hbdef
  have hb : b = (1 - p : ℝ) + (p : ℂ) * s := by
    rw [hbdef, Matrix.sub_apply, Matrix.one_apply_eq, ← hsdef]
    push_cast; ring
  have hbsq : 2 * p * (1 - p) * (1 - s.re) ≤ 1 - ‖b‖ ^ 2 := by
    have hsn : s.re ^ 2 + s.im ^ 2 ≤ 1 := by
      have := sq_le_one_iff₀ (norm_nonneg s) |>.2 hs
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
    rw [hb, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
    nlinarith [mul_nonneg hp0.le hp0.le]
  have h1s : 0 < 1 - s.re := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hpos : 0 < 1 - ‖b‖ ^ 2 := lt_of_lt_of_le (by positivity) hbsq
  have hb1 : ‖b‖ < 1 := by
    have := norm_nonneg b
    nlinarith
  have hμ : ‖closeMean ν β b‖ ≤ 1 / (1 - ‖b‖) := by
    have hb' : ¬ ‖b‖ = 1 := hb1.ne
    simp only [closeMean, hb', ↓reduceIte]
    have hpt : ∀ y, ‖closeGamma b (closePhase β y)‖ ≤ 1 / (1 - ‖b‖) := by
      intro y
      have hz := norm_closePhase hβ y
      have hden : 1 - ‖b‖ ≤ ‖1 - b * closePhase β y‖ := by
        have := norm_sub_norm_le (1 : ℂ) (b * closePhase β y)
        rw [norm_one, norm_mul, hz, mul_one] at this
        linarith
      rw [closeGamma, norm_div, hz]
      exact one_div_le_one_div_of_le (by linarith) hden
    have := norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hpt)
    rwa [probReal_univ, mul_one] at this
  have h2 : 1 / (1 - ‖b‖) ≤ 2 / (1 - ‖b‖ ^ 2) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [norm_nonneg b]
  have h3 : 2 / (1 - ‖b‖ ^ 2) ≤ 2 / (2 * p * (1 - p) * (1 - s.re)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hbsq
  calc ‖closeMean ν β b‖ * siteEnergy S i
      ≤ (2 / (2 * p * (1 - p) * (1 - s.re))) *
          (16 * (N : ℝ) ^ 2 / Real.pi ^ 2 * (1 - s.re)) :=
        mul_le_mul (hμ.trans (h2.trans h3)) hd hd0 (by positivity)
    _ = 16 * (N : ℝ) ^ 2 / (Real.pi ^ 2 * (p * (1 - p))) := by
        field_simp

end SiPt

section SiCopy

variable {ι : Type*} [DecidableEq ι] {ncp : ℕ}

/-- With an open copy, `0 < p < 1` and `p(1 − p) ≥ βτ`. -/
theorem si_copyP (hncp : 0 < ncp) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (A : Finset (ι × Fin ncp)) (i : ι) (hn : 0 < openCount A i) :
    0 < copyP τ A i ∧ copyP τ A i < 1 ∧
      copyBeta τ ncp * τ ≤ copyP τ A i * (1 - copyP τ A i) := by
  have hn0 : (0 : ℝ) < ncp := by exact_mod_cast hncp
  have hβ : 0 < copyBeta τ ncp := div_pos (by linarith) hn0
  have hβn : copyBeta τ ncp * ncp = 1 - τ := by unfold copyBeta; field_simp
  have hk1 : (1 : ℝ) ≤ openCount A i := by exact_mod_cast hn
  have hkn : (openCount A i : ℝ) ≤ ncp := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  set t := copyT τ A i with htdef
  have hte : t = τ + copyBeta τ ncp * openCount A i := rfl
  have ht1 : t ≤ 1 := by rw [hte]; nlinarith
  have htβ : τ + copyBeta τ ncp ≤ t := by rw [hte]; nlinarith
  have ht0 : 0 < t := by linarith
  refine ⟨div_pos hβ ht0, by rw [copyP, div_lt_one ht0]; linarith, ?_⟩
  have hpe : copyP τ A i * (1 - copyP τ A i) = copyBeta τ ncp * (t - copyBeta τ ncp) / t ^ 2 := by
    unfold copyP
    rw [← htdef]
    field_simp
  rw [hpe, le_div_iff₀ (by positivity)]
  have h1 : t ^ 2 ≤ 1 := by nlinarith
  have h2 : copyBeta τ ncp * τ ≤ copyBeta τ ncp * (t - copyBeta τ ncp) :=
    mul_le_mul_of_nonneg_left (by linarith) hβ.le
  nlinarith [mul_pos hβ hτ0]

end SiCopy

/-- The integrand of (41.9) is bounded at a sample with nonnegative strengths. -/
theorem si_F_le (e : Experiment) [IsProbabilityMeasure e.shift] (hncp : 0 < e.ncp)
    (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1) {w : e.Sample} (hw : ∀ x, 0 ≤ w.2 x) (A : Finset (Fin e.m))
    (y : Fin e.m → ℝ) (κc q : ℝ) :
    |∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i| ≤
      (e.N : ℝ) ^ 2 * (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ))) +
        (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
  have hβ : 0 < copyBeta e.τ e.ncp := div_pos (by linarith) (by exact_mod_cast hncp)
  have hB1 : 0 ≤ 16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    have := mul_pos hβ hτ0
    positivity
  have hS := (e.state_unitary hτ0.le hτ1.le hw A y).1
  have hind : ∀ i, 0 ≤ (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) := fun i => by
    split_ifs <;> norm_num
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (add_nonneg (norm_nonneg _)
    (hind i)) (si_site_nonneg _ i))]
  have hmu : ∀ i, ‖e.copyMean w A y i‖ * siteEnergy (e.state w A y) i ≤
      16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) := by
    intro i
    unfold Experiment.copyMean
    split_ifs with hn
    · obtain ⟨hp0, hp1, hpp⟩ := si_copyP hncp hτ0 hτ1 (e.closed A) i hn
      refine (si_mean_site_le hS i hp0 hp1 e.shift hβ).trans ?_
      have := mul_pos hβ hτ0
      gcongr
    · simp only [norm_zero, zero_mul]; exact hB1
  have hsplit : ∑ i, (‖e.copyMean w A y i‖ + if κc * ‖e.resolvent w A y i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state w A y) i ≤
      ∑ i, (16 * (e.N : ℝ) ^ 2 / (Real.pi ^ 2 * (copyBeta e.τ e.ncp * e.τ)) +
        siteEnergy (e.state w A y) i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := si_site_nonneg (e.state w A y) i
    have h1 : (if κc * ‖e.resolvent w A y i i‖ ≤ q then (1 : ℝ) else 0) *
        siteEnergy (e.state w A y) i ≤ siteEnergy (e.state w A y) i := by
      split_ifs <;> simp [h0]
    rw [add_mul]
    exact add_le_add (hmu i) h1
  refine hsplit.trans ?_
  rw [Finset.sum_add_distrib, ← transEnergy_eq_sum_siteEnergy, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  have := transEnergy_le hS
  nlinarith

/-! ### Means on the experiment -/

section SiMeans

variable (e : Experiment) [IsProbabilityMeasure e.shift]

/-- The clock weights are nonnegative at nonnegative times. -/
theorem si_cw_nonneg (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (A : Finset (Fin m)) :
    0 ≤ clockWeight m s A := by
  unfold clockWeight
  have h1 : 0 ≤ 1 - Real.exp (-s) := by
    have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  positivity

/-- Each state law is a probability law. -/
theorem si_stateLaw_prob (A : Finset (Fin e.m)) :
    IsProbabilityMeasure (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  unfold stateLaw
  have : ∀ a : Fin e.m, IsProbabilityMeasure
      (if a ∈ A then e.shift else Measure.dirac (0 : ℝ)) :=
    fun a => by split_ifs <;> infer_instance
  infer_instance

/-- The shift average of a measurable, almost surely bounded state function is integrable
in the sample. -/
theorem si_wint (hmass : e.law Set.univ ≤ 1)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    {B : ℝ} (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2)
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) (A : Finset (Fin e.m)) :
    Integrable (fun w => ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A)) e.law ∧
    ∀ᵐ w ∂e.law, Integrable (fun y => G w A y) (stateLaw (fun _ : Fin e.m => e.shift) A) := by
  have : IsFiniteMeasure e.law := ⟨lt_of_le_of_lt hmass ENNReal.one_lt_top⟩
  have := si_stateLaw_prob e A
  refine ⟨Integrable.of_bound (StronglyMeasurable.integral_prod_right (f := fun w y => G w A y)
    (hm A).stronglyMeasurable).measurable.aestronglyMeasurable B ?_, ?_⟩
  · filter_upwards [hb] with w hw
    have h := norm_integral_le_of_norm_le_const (μ := stateLaw (fun _ : Fin e.m => e.shift) A)
      (C := B) (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)
    rwa [probReal_univ, mul_one] at h
  · filter_upwards [hb] with w hw
    exact Integrable.of_bound
      ((hm A).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hw A y)

/-- The mean of a measurable, almost surely bounded state function is a finite combination of
the clock weights; it is continuous in time. -/
theorem si_mean_sum (hmass : e.law Set.univ ≤ 1)
    {G : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ}
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => G p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |G w A y| ≤ B) :
    (∀ s, e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law) ∧
    Continuous fun s => e.mean G s := by
  have hs : ∀ s, e.mean G s = ∑ A, clockWeight e.m s A *
      ∫ w, ∫ y, G w A y ∂(stateLaw (fun _ : Fin e.m => e.shift) A) ∂e.law := fun s => by
    unfold Experiment.mean clockMix
    rw [integral_finsetSum _ fun A _ => (si_wint e hmass hm hb A).1.const_mul _]
    exact Finset.sum_congr rfl fun A _ => integral_const_mul _ _
  refine ⟨hs, ?_⟩
  simp only [hs]
  refine continuous_finsetSum _ fun A _ => Continuous.mul ?_ continuous_const
  unfold clockWeight
  fun_prop

/-- The mean is monotone: `0 ≤ G ≤ H` almost surely, `H` measurable and almost surely
bounded; it is nonnegative for nonnegative `G`. -/
theorem si_mean_mono (hmass : e.law Set.univ ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    {G H : e.Sample → Finset (Fin e.m) → (Fin e.m → ℝ) → ℝ} (hG : ∀ w A y, 0 ≤ G w A y)
    (hle : ∀ᵐ w ∂e.law, ∀ A y, G w A y ≤ H w A y)
    (hm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => H p.1 A p.2) {B : ℝ}
    (hb : ∀ᵐ w ∂e.law, ∀ A y, |H w A y| ≤ B) : 0 ≤ e.mean G s ∧ e.mean G s ≤ e.mean H s := by
  have hpos : ∀ w, 0 ≤ clockMix (fun _ => e.shift) (G w) s := fun w =>
    Finset.sum_nonneg fun A _ => mul_nonneg (si_cw_nonneg e.m hs A)
      (integral_nonneg fun y => hG w A y)
  refine ⟨integral_nonneg hpos, ?_⟩
  unfold Experiment.mean
  have hmix : Integrable (fun w => clockMix (fun _ => e.shift) (H w) s) e.law := by
    unfold clockMix
    exact integrable_finsetSum _ fun A _ => (si_wint e hmass hm hb A).1.const_mul _
  refine integral_mono_of_nonneg (ae_of_all _ hpos) hmix ?_
  have hi := fun A => (si_wint e hmass hm hb A).2
  rw [← ae_all_iff] at hi
  filter_upwards [hle, hi] with w hw hwi
  unfold clockMix
  refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (si_cw_nonneg e.m hs A)
  exact integral_mono_of_nonneg (ae_of_all _ fun y => hG w A y) (hwi A)
    (ae_of_all _ fun y => hw A y)

end SiMeans

/-- The energy facts of the experiment on `[0, T]`: `f̄ ≥ 0` is continuous, `f̄ ≤ 𝔣`, the
integrated energy `𝒟 ≤ t₀ 𝔣` and, under the incident bound (41.9), `0 ≤ ℰ ≤ ε 𝒟`. -/
theorem si_energy (e : Experiment) [IsProbabilityMeasure e.shift]
    (hmass : e.law Set.univ ≤ 1) (hncp : 0 < e.ncp) (hτ0 : 0 < e.τ) (hτ1 : e.τ < 1)
    {T κc q ε F : ℝ} (hε : 0 ≤ ε) (hinc : IncidentHyp e κc q ε T) (hF : e.fsup T ≤ F)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) :
    0 ≤ ∫ s in (0 : ℝ)..t₀, e.energy s ∧ ∫ s in (0 : ℝ)..t₀, e.energy s ≤ t₀ * F ∧
    0 ≤ ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ∧
    ∫ s in (0 : ℝ)..t₀, ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ≤
      ε * ∫ s in (0 : ℝ)..t₀, e.energy s := by
  have hw : ∀ᵐ w ∂e.law, ∀ x, 0 ≤ w.2 x := by
    filter_upwards [e.law_marks] with w hw x
    rcases hw x with h | h
    · rw [h]
    · rw [h]; unfold markProb; positivity
  have htm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) => transEnergy (e.state p.1 A p.2) :=
    fun A => by
      simp only [transEnergy_eq_sum_siteEnergy]
      exact Finset.measurable_sum _ fun i _ => si_site_meas e A i
  have hnn : ∀ w A y, 0 ≤ transEnergy (e.state w A y) := fun w A y => by
    rw [transEnergy_eq_sum_siteEnergy]; exact Finset.sum_nonneg fun i _ => si_site_nonneg _ i
  have htb : ∀ᵐ w ∂e.law, ∀ A y, |transEnergy (e.state w A y)| ≤
      (e.N : ℝ) ^ 2 * (8 * (e.N : ℝ) ^ 2 / Real.pi ^ 2) := by
    filter_upwards [hw] with w hw A y
    rw [abs_of_nonneg (hnn w A y)]
    exact transEnergy_le (e.state_unitary hτ0.le hτ1.le hw A y).1
  have hcont : Continuous e.energy := by
    unfold Experiment.energy
    exact continuous_const.mul (si_mean_sum e hmass htm htb).2
  have hE0 : ∀ s, 0 ≤ s → 0 ≤ e.energy s := fun s hs => mul_nonneg (by positivity)
    (si_mean_mono e hmass hs hnn (ae_of_all _ fun _ _ _ => le_rfl) htm htb).1
  have hbdd : BddAbove (e.energy '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddAbove
  have hEF : ∀ s ∈ Set.Icc 0 T, e.energy s ≤ F := fun s hs =>
    (le_csSup hbdd (Set.mem_image_of_mem _ hs)).trans hF
  have hD0 : 0 ≤ ∫ s in (0 : ℝ)..t₀, e.energy s :=
    intervalIntegral.integral_nonneg ht₀ fun s hs => hE0 s hs.1
  have hFm : ∀ A, Measurable fun p : e.Sample × (Fin e.m → ℝ) =>
      ∑ i, (‖e.copyMean p.1 A p.2 i‖ + if κc * ‖e.resolvent p.1 A p.2 i i‖ ≤ q then 1 else 0) *
        siteEnergy (e.state p.1 A p.2) i := fun A => si_F_meas e A κc q
  have hFb := hw.mono fun w hw A y => si_F_le e hncp hτ0 hτ1 hw A y κc q
  have hJ0 : ∀ w A y, 0 ≤ e.feedJ w A y := fun w A y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (div_nonneg (by linarith) (Nat.cast_nonneg _)) (add_nonneg hτ0.le (mul_nonneg
        (div_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))))
      (norm_nonneg _)) (si_site_nonneg _ i)
  have hJF : ∀ s ∈ Set.Icc 0 T, 0 ≤ ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ∧
      ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s ≤ ε * e.energy s := by
    intro s hs
    have h := si_mean_mono e hmass hs.1 hJ0 (ae_of_all _ fun w A y =>
      (e.feedJ_le hτ0.le hτ1.le w A y).trans (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by split_ifs <;> norm_num))
          (si_site_nonneg _ i))) hFm hFb
    refine ⟨mul_nonneg (by positivity) h.1, ?_⟩
    unfold Experiment.energy
    have := mul_le_mul_of_nonneg_left (h.2.trans (hinc.2 s hs)) (inv_nonneg.2 (sq_nonneg (e.N : ℝ)))
    linarith
  refine ⟨hD0, ?_, intervalIntegral.integral_nonneg ht₀ fun s hs =>
    (hJF s ⟨hs.1, hs.2.trans ht₀T⟩).1, ?_⟩
  · have := intervalIntegral.integral_mono_on ht₀ (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := F)) fun s hs => hEF s ⟨hs.1, hs.2.trans ht₀T⟩
    simpa [mul_comm] using this
  · by_cases hi : IntervalIntegrable (fun s => ((e.N : ℝ) ^ 2)⁻¹ * e.mean e.feedJ s) volume 0 t₀
    · rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht₀ hi ((hcont.intervalIntegrable _ _).const_mul _)
        fun s hs => (hJF s ⟨hs.1, hs.2.trans ht₀T⟩).2
    · rw [intervalIntegral.integral_undef hi]
      exact mul_nonneg hε hD0

/-! ### Measurability of the row quantities -/

section SiRowMeas

/-- The supremum of a lower set of integers. -/
theorem si_sSup_lower (A : Set ℤ) (hA : ∀ k ∈ A, ∀ j ≤ k, j ∈ A) (k₀ : ℤ) :
    sSup A = k₀ ↔ (k₀ ∈ A ∧ k₀ + 1 ∉ A) ∨ (k₀ = 0 ∧ (A = ∅ ∨ A = Set.univ)) := by
  by_cases he : A = ∅
  · subst he
    simp [Int.csSup_empty, eq_comm]
  by_cases hu : A = Set.univ
  · subst hu
    rw [Int.csSup_of_not_bddAbove not_bddAbove_univ]
    simp [eq_comm]
  obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
    by_contra h
    push Not at h
    exact hu (Set.eq_univ_of_forall h)
  have hne : A.Nonempty := Set.ne_empty_iff_nonempty.1 he
  have hbdd : BddAbove A := ⟨j, fun k hk => by
    by_contra hlt
    exact hj (hA k hk j (le_of_lt (not_le.1 hlt)))⟩
  have hmem := Int.csSup_mem hne hbdd
  have hnot : sSup A + 1 ∉ A := fun h => by
    have := le_csSup hbdd h
    omega
  simp only [he, hu, or_self, and_false, or_false]
  constructor
  · rintro rfl
    exact ⟨hmem, hnot⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ (le_csSup hbdd h1)
    by_contra hlt
    exact h2 (hA _ hmem _ (by omega))

/-- `Q(2^k)` is nondecreasing in `k` for `β ≤ 2 log 2`. -/
theorem si_Q_mono {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2 * Real.log 2) (b : ℝ) :
    Monotone fun k : ℤ => fsQ β b ((2 : ℝ) ^ k) := by
  refine monotone_int_of_le_succ fun k => ?_
  have h := (fsQ_ratio (b := b) hβ (zpow_pos two_pos k) one_le_two).1
  have hQ : 0 ≤ fsQ β b ((2 : ℝ) ^ k) := by
    unfold fsQ fsPsi
    split_ifs <;> positivity
  have h1 : (1 : ℝ) ≤ 2 ^ (2 - β / Real.log 2) := Real.one_le_rpow one_le_two (by
    rw [sub_nonneg, div_le_iff₀ (Real.log_pos one_lt_two)]; linarith)
  rw [zpow_add_one₀ two_ne_zero, mul_comm]
  nlinarith

/-- The dyadic row radius is a measurable function of `(E, b)`. -/
theorem si_R_meas {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2 * Real.log 2) :
    Measurable fun v : ℝ × ℝ => (2 : ℝ) ^ sSup {k : ℤ | fsQ β v.2 ((2 : ℝ) ^ k) ≤ v.1} := by
  have hQm : ∀ k : ℤ, Measurable fun v : ℝ × ℝ => fsQ β v.2 ((2 : ℝ) ^ k) := fun k => by
    unfold fsQ fsPsi Real.logb
    simp only [show (0 : ℝ) < 2 ^ k from zpow_pos two_pos k, ite_true]
    fun_prop
  have hκ : Measurable fun v : ℝ × ℝ => sSup {k : ℤ | fsQ β v.2 ((2 : ℝ) ^ k) ≤ v.1} := by
    refine measurable_to_countable' fun k₀ => ?_
    have hset : (fun v : ℝ × ℝ => sSup {k : ℤ | fsQ β v.2 ((2 : ℝ) ^ k) ≤ v.1}) ⁻¹' {k₀} =
        ({v | fsQ β v.2 ((2 : ℝ) ^ k₀) ≤ v.1} ∩ {v | v.1 < fsQ β v.2 ((2 : ℝ) ^ (k₀ + 1))}) ∪
        ({_v | k₀ = 0} ∩ ((⋂ k : ℤ, {v : ℝ × ℝ | v.1 < fsQ β v.2 ((2 : ℝ) ^ k)}) ∪
          ⋂ k : ℤ, {v : ℝ × ℝ | fsQ β v.2 ((2 : ℝ) ^ k) ≤ v.1})) := by
      ext v
      have hl := si_sSup_lower {k : ℤ | fsQ β v.2 ((2 : ℝ) ^ k) ≤ v.1}
        (fun k hk j hj => (si_Q_mono hβ hβ2 v.2 hj).trans hk) k₀
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hl, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_iInter, not_le, Set.eq_empty_iff_forall_notMem,
        Set.eq_univ_iff_forall]
    rw [hset]
    refine ((measurableSet_le (hQm k₀) measurable_fst).inter
      (measurableSet_lt measurable_fst (hQm (k₀ + 1)))).union
      ((MeasurableSet.const _).inter ((MeasurableSet.iInter fun k =>
        measurableSet_lt measurable_fst (hQm k)).union (MeasurableSet.iInter fun k =>
        measurableSet_le (hQm k) measurable_fst)))
  exact measurable_from_top.comp hκ

variable {N : ℕ} [NeZero N] {α : Type*} [MeasurableSpace α] {S : α → Matrix (Site N) (Site N) ℂ}

omit [NeZero N] in
theorem si_W_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatW (S p) i k := by
  unfold scatW
  have : Measurable fun p => (S p - 1) i k := by
    simp only [Matrix.sub_apply]
    exact (hS i k).sub measurable_const
  exact this.norm.pow_const 2

theorem si_alpha_meas (hS : ∀ i k, Measurable fun p => S p i k) (i : Site N) :
    Measurable fun p => scatAlpha (S p) i :=
  Finset.measurable_sum _ fun k _ => si_W_meas hS i k

theorem si_P_meas (hS : ∀ i k, Measurable fun p => S p i k) (i k : Site N) :
    Measurable fun p => scatP (S p) i k :=
  (si_W_meas hS i k).div (si_alpha_meas hS i)

theorem si_wH_meas (hS : ∀ i k, Measurable fun w => S w i k) (i k : Site N) :
    Measurable fun w => wH (scatW (S w)) i k := by
  have hW : ∀ a c, Measurable fun w => scatW (S w) a c := si_W_meas hS
  have : Measurable fun w => wQ (scatW (S w)) i k := by
    unfold wQ wAlpha
    fun_prop
  unfold wH
  fun_prop

theorem si_Q_meas (β : ℝ) : Measurable fun v : ℝ × ℝ => fsQ β v.1 v.2 := by
  unfold fsQ fsPsi Real.logb
  refine (measurable_snd.pow_const 2).mul (Measurable.ite
    (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const)
  fun_prop

/-- The row quantities `E_i`, `l_i`, `R_i`, `q_i(R)` and `𝒩_j(R; A, δ)` are measurable in a
parameter on which `S`, `b` and `R` depend measurably. -/
theorem si_row_meas (hS : ∀ i k, Measurable fun p => S p i k) {b R : α → ℝ}
    (hb : Measurable b) (hR : Measurable R) {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2 * Real.log 2)
    (i : Site N) :
    Measurable (fun p => fsE (S p) β (b p) i) ∧ Measurable (fun p => fsL (S p) β (b p) i) ∧
    Measurable (fun p => rowRadius (S p) β (b p) i) ∧
    Measurable (fun p => rowQR (scatW (S p)) (R p) i) ∧
    ∀ A δ : ℝ, Measurable fun p => localAp (scatW (S p)) (R p) A δ i := by
  have hQ : ∀ r : ℝ, Measurable fun p => fsQ β (b p) r := fun r =>
    (si_Q_meas β).comp (hb.prodMk measurable_const)
  have hE : ∀ i, Measurable fun p => fsE (S p) β (b p) i := fun i =>
    Finset.measurable_sum _ fun k _ => (si_P_meas hS i k).mul (hQ _)
  have hq : ∀ i, Measurable fun p => rowQR (scatW (S p)) (R p) i := fun i => by
    unfold rowQR wP wAlpha
    refine Finset.measurable_sum _ fun k _ => ((si_W_meas hS i k).div
      (Finset.measurable_sum _ fun l _ => si_W_meas hS i l)).mul
      (measurable_const.min (measurable_const.div (hR.pow_const 2)))
  refine ⟨hE i, Finset.measurable_sum _ fun k _ => (si_P_meas hS i k).mul
    (Real.continuous_sqrt.measurable.comp (hQ _)), ?_, hq i, fun A δ => ?_⟩
  · have h := (si_R_meas hβ hβ2).comp ((hE i).prodMk hb)
    exact h
  · unfold localAp
    simp only [Finset.sum_filter]
    refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_
      (Finset.measurable_sum _ fun l _ => si_W_meas hS k l) measurable_const
    exact (measurableSet_le measurable_const (measurable_const.mul hR)).inter
      (measurableSet_le measurable_const (hq k))

end SiRowMeas

/-! ### The integrands of §44.1 -/

section SiInt

variable {N : ℕ} [NeZero N]

theorem si_profU (β b r : ℝ) :
    profU (fun v => β / 2 * Real.exp (-(β * |v|))) b r = fsQ β b r := by
  unfold profU fsQ fsPsi
  split_ifs <;> simp

theorem si_Q_bd {β : ℝ} (hβ : 0 ≤ β) (b r : ℝ) :
    0 ≤ fsQ β b r ∧ fsQ β b r ≤ r ^ 2 * (β / 2) := by
  unfold fsQ fsPsi
  split_ifs
  · refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)⟩
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
      have := abs_nonneg (Real.logb 2 r - b); nlinarith))
  · simp only [mul_zero, le_refl, true_and]; positivity

theorem si_r_le (i k : Site N) :
    ‖siteVec N i - siteVec N k‖ ^ 2 ≤ ∑ a, ∑ c, ‖siteVec N a - siteVec N c‖ ^ 2 :=
  (Finset.single_le_sum (f := fun c => ‖siteVec N i - siteVec N c‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (f := fun a => ∑ c, ‖siteVec N a - siteVec N c‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

variable {α : Type*} [MeasurableSpace α] {S : α → Matrix (Site N) (Site N) ℂ}
  {G : α → Site N → ℝ} {b : α → ℝ}

theorem si_integrands (hS : ∀ i k, Measurable fun p => S p i k)
    (hG : ∀ i, Measurable fun p => G p i) (hb : Measurable b)
    (hU : ∀ p, S p ∈ unitaryGroup (Site N) ℂ) {Gm : ℝ} (hG0 : ∀ p i, 0 ≤ G p i)
    (hGm : ∀ p i, G p i ≤ Gm) {β : ℝ} (hβ : 0 < β) (hβ8 : β ≤ Real.log 2 / 8) :
    let w := fun p i k => G p i * fsQ β (b p) ‖siteVec N i - siteVec N k‖
    let Good := fun F : α → ℝ => Measurable F ∧ ∃ B, ∀ p, 0 ≤ F p ∧ F p ≤ B
    Good (fun p => wEnergy (S p) (w p)) ∧
    (∀ A, 1 ≤ A → Good (fun p => lossPmax A (S p) (w p))) ∧
    (∀ h a A δ Kap D, Good (fun p => fsCrowd (S p) (G p) β (b p) h a A δ Kap D)) ∧
    (∀ h a σ₀ A Af εf, Good (fun p => fsAnnulus (S p) (G p) β (b p) h a σ₀ A Af εf)) ∧
    (∀ c cl C₀ ϑ, Good (fun p => clipWeak (S p) (G p) (fun j => rowRadius (S p) β (b p) j)
      (fun v => β / 2 * Real.exp (-(β * |v|))) (b p) c cl C₀ ϑ)) := by
  intro w Good
  set n := (Fintype.card (Site N) : ℝ)
  set R₂ := ∑ a : Site N, ∑ c : Site N, ‖siteVec N a - siteVec N c‖ ^ 2
  have hR₂ : 0 ≤ R₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hβ2 : β ≤ 2 * Real.log 2 := by have := Real.log_pos one_lt_two; linarith
  set Gm' := max Gm 0
  have hGm' : ∀ p i, G p i ≤ Gm' := fun p i => (hGm p i).trans (le_max_left _ _)
  have hGm0 : 0 ≤ Gm' := le_max_right _ _
  have hW : ∀ i k, Measurable fun p => scatW (S p) i k := si_W_meas hS
  have hα' : ∀ i, Measurable fun p => scatAlpha (S p) i := si_alpha_meas hS
  have hP : ∀ i k, Measurable fun p => scatP (S p) i k := si_P_meas hS
  have hH : ∀ i k, Measurable fun p => wH (scatW (S p)) i k := si_wH_meas hS
  have hQ : ∀ r : ℝ, Measurable fun p => fsQ β (b p) r := fun r =>
    (si_Q_meas β).comp (hb.prodMk measurable_const)
  have hrow := fun j => si_row_meas hS hb (R := fun p => rowRadius (S p) β (b p) j)
    ((si_row_meas hS hb (R := b) hb hβ hβ2 j).2.2.1) hβ hβ2 j
  have hw : ∀ i k, Measurable fun p => w p i k := fun i k => (hG i).mul (hQ _)
  have hwin : ∀ j h a, MeasurableSet {p | IsWindowRow (S p) β (b p) a h j} := fun j h a => by
    have h1 := (hrow j).1
    have h2 := (hrow j).2.1
    have h3 := (hrow j).2.2.1
    have m1 : Measurable fun p => a * Real.sqrt (fsE (S p) β (b p) j) := by fun_prop
    have m2 : Measurable fun p => |Real.logb 2 (rowRadius (S p) β (b p) j) - b p| := by
      unfold Real.logb; fun_prop
    exact ((measurableSet_lt (f := fun _ => (0 : ℝ)) measurable_const h1).inter
      (measurableSet_le m1 h2)).inter (measurableSet_le m2 measurable_const)
  have hwb : ∀ p i k, 0 ≤ w p i k ∧ w p i k ≤ Gm' * (R₂ * (β / 2)) := fun p i k =>
    si_mul_bd ⟨hG0 p i, hGm' p i⟩ ⟨(si_Q_bd hβ.le _ _).1, (si_Q_bd hβ.le _ _).2.trans
      (mul_le_mul_of_nonneg_right (si_r_le i k) (by positivity))⟩
  have hEb : ∀ p j, 0 ≤ fsE (S p) β (b p) j ∧ fsE (S p) β (b p) j ≤ n * (1 * (R₂ * (β / 2))) :=
    fun p j => si_sum_bd _ (by positivity) fun k _ => si_mul_bd
      ⟨si_P_nonneg _ _ _, si_P_le_one _ _ _⟩ ⟨(si_Q_bd hβ.le _ _).1, (si_Q_bd hβ.le _ _).2.trans
        (mul_le_mul_of_nonneg_right (si_r_le j k) (by positivity))⟩
  have hαb : ∀ p j, 0 ≤ scatAlpha (S p) j ∧ scatAlpha (S p) j ≤ n * 4 :=
    fun p j => ⟨si_alpha_nonneg _ _, si_alpha_le (hU p) j⟩
  have hWb : ∀ p i k, 0 ≤ scatW (S p) i k ∧ scatW (S p) i k ≤ 4 :=
    fun p i k => ⟨si_W_nonneg _ _ _, si_W_le (hU p) i k⟩
  refine ⟨⟨Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (hW i k).mul (hw i k), _, fun p => si_sum_bd _ (by positivity) fun i _ =>
      si_sum_bd _ (by positivity) fun k _ => si_mul_bd (hWb p i k) (hwb p i k)⟩,
    fun A hA => ⟨?_, ?_⟩, fun h a A δ Kap D => ⟨?_, ?_⟩, fun h a σ₀ A Af εf => ⟨?_, ?_⟩,
    fun c cl C₀ ϑ => ⟨?_, ?_⟩⟩
  · have hc : ∀ i k, Measurable fun p => clipAmax A (S p) i k := fun i k =>
      (hH i k).max measurable_const
    unfold lossPmax
    simp only [Real.posLog_apply]
    fun_prop
  · have hA0 : 0 < A⁻¹ := by positivity
    have hc : ∀ p i k, A⁻¹ ≤ clipAmax A (S p) i k ∧ clipAmax A (S p) i k ≤ 1 := fun p i k =>
      ⟨le_max_right _ _, max_le (si_wH_bd _ _ _).2 (inv_le_one_of_one_le₀ hA)⟩
    have hlog : ∀ x, 0 ≤ x → x ≤ A → 0 ≤ Real.posLog x ∧ Real.posLog x ≤ A := fun x hx hxA =>
      ⟨Real.posLog_nonneg, (Real.posLog_le_abs x).trans (by rw [abs_of_nonneg hx]; exact hxA)⟩
    have hr1 : ∀ p i j k, 0 ≤ min (clipAmax A (S p) i j) (clipAmax A (S p) j k) /
        (clipAmax A (S p) i k + clipAmax A (S p) i j * clipAmax A (S p) j k) ∧
        min (clipAmax A (S p) i j) (clipAmax A (S p) j k) /
        (clipAmax A (S p) i k + clipAmax A (S p) i j * clipAmax A (S p) j k) ≤ A := by
      intro p i j k
      have h1 := hc p i j; have h2 := hc p j k; have h3 := hc p i k
      have hd : A⁻¹ ≤ clipAmax A (S p) i k + clipAmax A (S p) i j * clipAmax A (S p) j k := by
        nlinarith
      refine ⟨div_nonneg (le_min (hA0.le.trans h1.1) (hA0.le.trans h2.1)) (by linarith),
        (div_le_iff₀ (by linarith)).2 ?_⟩
      have := min_le_left (clipAmax A (S p) i j) (clipAmax A (S p) j k)
      have : A * A⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      nlinarith
    have hr2 : ∀ p i j k, 0 ≤ clipAmax A (S p) i j / clipAmax A (S p) j k ∧
        clipAmax A (S p) i j / clipAmax A (S p) j k ≤ A := by
      intro p i j k
      have h1 := hc p i j; have h2 := hc p j k
      refine ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).2 ?_⟩
      have : A * A⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      nlinarith
    exact ⟨_, fun p => si_sum_bd _ (by positivity) fun j _ => si_sum_bd _ (by positivity)
      fun i _ => si_sum_bd _ (by positivity) fun k _ => si_mul_bd (si_mul_bd (si_mul_bd
        (hαb p j) ⟨si_P_nonneg _ _ _, si_P_le_one _ _ _⟩) ⟨si_P_nonneg _ _ _, si_P_le_one _ _ _⟩)
        (show 0 ≤ _ ∧ _ ≤ Gm' * (R₂ * (β / 2)) * A + Gm' * (R₂ * (β / 2)) * A from
          let h1 := si_mul_bd (hwb p i k) (hlog _ (hr1 p i j k).1 (hr1 p i j k).2)
          let h2 := si_mul_bd (hwb p i j) (hlog _ (hr2 p i j k).1 (hr2 p i j k).2)
          ⟨add_nonneg h1.1 h2.1, add_le_add h1.2 h2.2⟩)⟩
  · unfold fsCrowd
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_
      (((hG j).mul (hα' j)).mul (hrow j).1) measurable_const
    exact (hwin j h a).inter (measurableSet_lt measurable_const ((hrow j).2.2.2.2 A δ))
  · exact ⟨_, fun p => si_sum_bd _ (M := Gm' * (n * 4) * (n * (1 * (R₂ * (β / 2)))))
      (by positivity) fun j _ => by
      split_ifs
      · exact si_mul_bd (si_mul_bd ⟨hG0 p j, hGm' p j⟩ (hαb p j)) (hEb p j)
      · exact ⟨le_rfl, by positivity⟩⟩
  · unfold fsAnnulus
    simp only [Finset.sum_filter]
    refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_
      (((hG j).mul ((si_Q_meas β).comp (hb.prodMk (hrow j).2.2.1))).mul
        (Finset.measurable_sum _ fun i _ => Measurable.ite ?_ (hW j i) measurable_const))
      measurable_const
    · exact hwin j h a
    · exact (measurableSet_le ((hrow j).2.2.1.const_mul σ₀) measurable_const).inter
        ((measurableSet_le measurable_const ((hrow j).2.2.1.const_mul A)).inter
        (measurableSet_le (hH j i) measurable_const))
  · refine ⟨_, fun p => si_sum_bd _ (M := Gm' * (n * (1 * (R₂ * (β / 2)))) * (n * 4))
      (by positivity) fun j _ => ?_⟩
    split_ifs with hj
    · have hQR := rowRadius_spec (S p) hβ hβ8 hj.1.1
      exact si_mul_bd (si_mul_bd ⟨hG0 p j, hGm' p j⟩ ⟨(si_Q_bd hβ.le _ _).1,
        hQR.2.1.trans (hEb p j).2⟩) (si_sum_bd _ (by positivity) fun i _ => hWb p j i)
    · exact ⟨le_rfl, by positivity⟩
  · unfold clipWeak
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ =>
      Measurable.ite ?_ (((hG j).mul (hW j i)).mul (by simp only [si_profU]; exact hQ _))
        measurable_const
    exact (measurableSet_le measurable_const (hrow j).2.2.2.1).inter
      ((measurableSet_le ((hrow j).2.2.1.const_mul cl) measurable_const).inter
      ((measurableSet_le measurable_const ((hrow j).2.2.1.const_mul C₀)).inter
      ((measurableSet_le ((si_row_meas hS hb (hrow j).2.2.1 hβ hβ2 i).2.2.2.1)
        measurable_const).inter (measurableSet_le (hH i j) measurable_const))))
  · refine ⟨_, fun p => si_sum_bd _ (by positivity) fun j _ => si_sum_bd _
      (M := Gm' * 4 * (R₂ * (β / 2))) (by positivity) fun i _ => ?_⟩
    split_ifs
    · rw [si_profU]
      exact si_mul_bd (si_mul_bd ⟨hG0 p j, hGm' p j⟩ (hWb p j i)) ⟨(si_Q_bd hβ.le _ _).1,
        (si_Q_bd hβ.le _ _).2.trans (mul_le_mul_of_nonneg_right (si_r_le i j) (by positivity))⟩
    · exact ⟨le_rfl, by positivity⟩

theorem si_rowZ_eq {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ)
    (f : Site N → EuclideanSpace ℝ (Fin 5)) (j : Site N) :
    rowZ (scatW S) f j = vecYsq S f j j / scatAlpha S j := by
  have hrow := si_row_sum hS j
  have h1 : (vecY S f j j).1 = rowCent (scatW S) f j := by
    have e : ∀ l, (S j l * (starRingEnd ℂ) (S j l)).re = ‖S j l‖ ^ 2 := fun l => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    simp only [vecY, e, ite_true, rowCent]
    have h2 : (∑ l, ‖S j l‖ ^ 2 • f l) - f j = ∑ l, ‖S j l‖ ^ 2 • (f l - f j) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow, one_smul]
    rw [h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases h : j = l
    · subst h; simp
    · rw [si_S_sq S h]
  have h2 : (vecY S f j j).2 = 0 := by
    simp only [vecY]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Complex.mul_conj, Complex.ofReal_im, zero_smul]
  unfold rowZ vecYsq
  rw [h1, h2, norm_zero]
  simp [wAlpha, scatAlpha]

theorem si_rowZ_cont (S : Matrix (Site N) (Site N) ℂ) (R : ℝ) (j : Site N) :
    Continuous fun x => rowZ (scatW S) (sphereTest N R x) j := by
  have h : ∀ k, Continuous fun x => scatW S j k •
      (sphereTest N R x k - sphereTest N R x j) := fun k =>
    ((si_test_cont R k).sub (si_test_cont R j)).const_smul (scatW S j k)
  exact ((continuous_finsetSum _ fun k _ => h k).norm.pow 2).div_const _

theorem si_profPsi (β b r : ℝ) :
    profPsi (fun v => β / 2 * Real.exp (-(β * |v|))) b r = fsPsi β b r := by
  unfold profPsi fsPsi; rfl

theorem si_clipZ_le {C₀ L : ℝ} {g : ℝ × ℝ → ℝ} (hg : TorusDensity N C₀ L g) (m : ℕ)
    (y : ℝ × ℝ) {S : Matrix (Site N) (Site N) ℂ} (hS : S ∈ unitaryGroup (Site N) ℂ) {β : ℝ}
    (hβ : 0 < β) {Z : ℝ} (hZ : 0 ≤ Z) (c rs : ℝ) :
    ∫ z in (0 : ℝ)..Z, clipZ N m g y S (fun v => β / 2 * Real.exp (-(β * |v|))) (c + z) rs ≤
      testAt N m g y (fun f => fsVar S (fun i => if rs ^ 2 ≤
        rowEn (scatW S) (siteVec N) i / scatAlpha S i then 1 else 0) (vecYsq S f)) := by
  set χ : Site N → ℝ := fun i => if rs ^ 2 ≤ rowEn (scatW S) (siteVec N) i / scatAlpha S i
    then 1 else 0 with hχ
  have hχ1 : ∀ j, 0 ≤ χ j ∧ χ j ≤ 1 := fun j => by simp only [hχ]; split_ifs <;> norm_num
  set T : Site N → ℝ := fun j => testAt N m g y (fun f => rowZ (scatW S) f j) with hTd
  have hT0 : ∀ j, 0 ≤ T j := fun j => si_tA_nonneg hg _ _ fun f =>
    div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => si_W_nonneg _ _ _)
  have hψc : ∀ r : ℝ, Continuous fun z => fsPsi β (c + z) r := fun r => by
    unfold fsPsi
    split_ifs
    · fun_prop
    · exact continuous_const
  have e : ∀ z, clipZ N m g y S (fun v => β / 2 * Real.exp (-(β * |v|))) (c + z) rs =
      ∑ j, ∑ i, (χ j * scatP S j i * T j) * fsPsi β (c + z) ‖siteVec N i - siteVec N j‖ := by
    intro z
    unfold clipZ
    simp only [Finset.sum_filter, si_profPsi]
    rw [si_tA_sum hg _ _ _ _ fun j _ => by
      split_ifs
      · exact continuous_const.mul (si_rowZ_cont S _ j)
      · exact continuous_const]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hχ]
    split_ifs
    · rw [si_tA_const_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · simp [testAt]
  have hI : ∫ z in (0 : ℝ)..Z, clipZ N m g y S (fun v => β / 2 * Real.exp (-(β * |v|)))
      (c + z) rs = ∑ j, ∑ i, (χ j * scatP S j i * T j) *
        ∫ z in (0 : ℝ)..Z, fsPsi β (c + z) ‖siteVec N i - siteVec N j‖ := by
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
      · exact fun i _ => Continuous.intervalIntegrable (continuous_const.mul (hψc _)) _ _
    · exact fun j _ => Continuous.intervalIntegrable
        (continuous_finsetSum _ fun i _ => continuous_const.mul (hψc _)) _ _
  have hψ1 : ∀ r : ℝ, ∫ z in (0 : ℝ)..Z, fsPsi β (c + z) r ≤ 1 := by
    intro r
    rcases lt_or_ge 0 r with hr | hr
    · exact offset_integral hβ hr hZ
    · have : ∀ z, fsPsi β (c + z) r = 0 := fun z => by
        unfold fsPsi; rw [ite_eq_right_iff.2 fun h => absurd h (not_lt.2 hr)]
      simp [this]
  rw [hI]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (show ∑ j, χ j * T j ≤ _ from ?_)
  · have hχT : 0 ≤ χ j * T j := mul_nonneg (hχ1 j).1 (hT0 j)
    calc ∑ i, (χ j * scatP S j i * T j) *
          ∫ z in (0 : ℝ)..Z, fsPsi β (c + z) ‖siteVec N i - siteVec N j‖
        ≤ ∑ i, (χ j * scatP S j i * T j) * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hψ1 _)
            (mul_nonneg (mul_nonneg (hχ1 j).1 (si_P_nonneg _ _ _)) (hT0 j))
      _ = χ j * T j * ∑ i, scatP S j i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ χ j * T j := by simpa using mul_le_mul_of_nonneg_left (si_sumP_le _ _) hχT
  · have hc : ∀ j, Continuous fun x => χ j * rowZ (scatW S) (sphereTest N (2 ^ m) x) j :=
      fun j => continuous_const.mul (si_rowZ_cont _ _ j)
    have hlin : ∑ j, χ j * T j = testAt N m g y (fun f => ∑ j, χ j * rowZ (scatW S) f j) := by
      rw [si_tA_sum hg _ _ _ (fun j f => χ j * rowZ (scatW S) f j) fun j _ => hc j]
      exact Finset.sum_congr rfl fun j _ => (si_tA_const_mul _ _ _ _).symm
    rw [hlin]
    refine si_tA_mono hg _ _ (continuous_finsetSum _ fun j _ => hc j) ?_ fun x => ?_
    · have hY := si_testVar_cont S (fun l => si_F_cont (N := N) (2 ^ m) l)
      have hcχ : Continuous fun x => fsVar S χ
          (fun i k => ‖testVar S (fsCplx (sphereTest N (2 ^ m) x)) i k‖ ^ 2) := by
        unfold fsVar
        fun_prop
      refine hcχ.congr fun x => ?_
      congr 1
      funext i k
      exact testVar_norm_sq _ _ i k
    · set f := sphereTest N (2 ^ m) x
      have hY0 : ∀ i k, 0 ≤ vecYsq S f i k := fun i k => by
        rw [← testVar_norm_sq]; exact sq_nonneg _
      unfold fsVar
      have h2 : 0 ≤ ∑ i, ∑ j, max (χ i) (χ j) * wH (scatW S) i j * vecYsq S f i j :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg
          (le_max_of_le_left (hχ1 i).1) (si_wH_bd S i j).1) (hY0 i j)
      have h3 : 0 ≤ ∑ i, ∑ j, ∑ k, χ j * scatAlpha S j * wH (scatW S) i j * wH (scatW S) j k *
          vecYsq S f i k :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hχ1 j).1 (si_alpha_nonneg S j))
            (si_wH_bd S i j).1) (si_wH_bd S j k).1) (hY0 i k)
      have h1 : ∑ j, χ j * rowZ (scatW S) f j = ∑ i, χ i * vecYsq S f i i / scatAlpha S i :=
        Finset.sum_congr rfl fun j _ => by rw [si_rowZ_eq hS, mul_div_assoc]
      linarith

end SiInt

end Anderson2D.Variation
