module

public import Anderson2D.Assign.RunTools

/-!
# Acceptance sets of one square

A local run on one square gives, for every law of the past of the square with allowed blocks and
independent draws, sets of accepted histories before each correction, §27.2.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder unitInterval

noncomputable section

namespace Anderson2D.Assign

variable {n l : ℕ} {κ : Type}

/-! ### Truncated histories -/

/-- The history before the correction of the join `j`: the blocks at the earlier joins and the
draws before the join. -/
def run_cb (F : Fr n) (j : ℕ) (p : Run_HS l n κ) : Run_HS l n κ :=
  (fun i => if i < j then p.1 i else 0, fun i => if (i : ℕ) < F.k j then p.2 i else 0)

/-- The past of the stage `j`: the blocks at the earlier joins and the draws of the earlier
stages. -/
def run_past (F : Fr n) (j : ℕ) (p : Run_HS l n κ) : Run_HS l n κ :=
  (fun i => if i < j then p.1 i else 0, fun i => if (i : ℕ) < F.lo j then p.2 i else 0)

/-- The past of the stage `j` with the draws `g` in the stage. -/
def run_nxt (F : Fr n) (j : ℕ) (p : Run_HS l n κ) (g : Fin n → Site l → ℝ) : Run_HS l n κ :=
  (p.1, fun i => if (i : ℕ) < F.lo j then p.2 i else if (i : ℕ) < F.k j then g i else 0)

/-- A history with the blocks `e` at the join `j`. -/
def run_upd (j : ℕ) (p : Run_HS l n κ) (e : Run_Bk l κ) : Run_HS l n κ :=
  (fun i => if i = j then e else p.1 i, p.2)

/-- The first node of a stage is at most the last one. -/
theorem run_lo_le (F : Fr n) (hm : StrictMono F.k) (j : ℕ) : F.lo j ≤ F.k j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact (hm (Nat.lt_succ_self j)).le

/-- A stage extends its past. -/
theorem run_nxt_past (F : Fr n) (hm : StrictMono F.k) (j : ℕ) (p : Run_HS l n κ) :
    run_nxt F j (run_past F j p) p.2 = run_cb F j p := by
  have h := run_lo_le F hm j
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [run_nxt, run_past, run_cb]
  by_cases h1 : (i : ℕ) < F.lo j
  · simp [h1, h1.trans_le h]
  · simp [h1]

/-- The past of the next stage adds the blocks of the join. -/
theorem run_past_succ (F : Fr n) (j : ℕ) (p : Run_HS l n κ) :
    run_past F (j + 1) p = run_upd j (run_cb F j p) (p.1 j) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [run_past, run_upd, run_cb]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.trans (Nat.lt_succ_self j)]
  · subst h
    simp
  · simp [h.ne', show ¬ i < j + 1 by omega, show ¬ i < j by omega]

/-- The truncation before a correction is measurable. -/
theorem run_cb_meas (F : Fr n) (j : ℕ) : Measurable (run_cb (l := l) (κ := κ) F j) := by
  refine (Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun i => ?_)
  · by_cases h : i < j
    · simp only [h, ite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [h, ite_false]
      exact measurable_const
  · by_cases h : (i : ℕ) < F.k j
    · simp only [h, ite_true]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [h, ite_false]
      exact measurable_const

/-- The past of a stage is measurable. -/
theorem run_past_meas (F : Fr n) (j : ℕ) : Measurable (run_past (l := l) (κ := κ) F j) := by
  refine (Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun i => ?_)
  · by_cases h : i < j
    · simp only [h, ite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [h, ite_false]
      exact measurable_const
  · by_cases h : (i : ℕ) < F.lo j
    · simp only [h, ite_true]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [h, ite_false]
      exact measurable_const

/-- The extension by a stage is measurable. -/
theorem run_nxt_meas (F : Fr n) (j : ℕ) :
    Measurable fun q : Run_HS l n κ × (Fin n → Site l → ℝ) => run_nxt F j q.1 q.2 := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_)
  by_cases h : (i : ℕ) < F.lo j
  · simp only [h, ite_true]
    exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  · by_cases h' : (i : ℕ) < F.k j
    · simp only [h, h', ite_true, ite_false]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [h, h', ite_false]
      exact measurable_const

/-- The insertion of the blocks of a join is measurable. -/
theorem run_upd_meas (j : ℕ) :
    Measurable fun q : Run_HS l n κ × Run_Bk l κ => run_upd j q.1 q.2 := by
  refine (Measurable.of_eval fun i => ?_).prodMk (measurable_snd.comp measurable_fst)
  by_cases h : i = j
  · simp only [h, ite_true]
    exact measurable_snd
  · simp only [h, ite_false]
    exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)

/-- Before the correction of the join `j` the insertion at `j` is not read. -/
theorem run_cb_upd (F : Fr n) (j : ℕ) (p : Run_HS l n κ) (e : Run_Bk l κ) :
    run_cb F j (run_upd j p e) = run_cb F j p := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [run_cb, run_upd]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

/-- The truncation is idempotent. -/
theorem run_cb_cb (F : Fr n) (j : ℕ) (p : Run_HS l n κ) :
    run_cb F j (run_cb F j p) = run_cb F j p := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · simp only [run_cb]
    split_ifs <;> rfl

/-- The past of a stage is truncated. -/
theorem run_past_past (F : Fr n) (j : ℕ) (p : Run_HS l n κ) :
    run_past F j (run_past F j p) = run_past F j p := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · simp only [run_past]
    split_ifs <;> rfl

/-- The history before a correction is read from the past of the next stage. -/
theorem run_cb_past (F : Fr n) (j : ℕ) (p : Run_HS l n κ) :
    run_cb F j (run_past F (j + 1) p) = run_cb F j p := by
  rw [run_past_succ, run_cb_upd, run_cb_cb]

/-! ### Simulated histories -/

/-- The past of a stage as a function of the uniform variables and the draws, for given maps to the
blocks. -/
def run_sim (F : Fr n) (f : ℕ → Run_HS l n κ × I → Run_Bk l κ) (u : ℕ → I)
    (g : Fin n → Site l → ℝ) : ℕ → Run_HS l n κ
  | 0 => 0
  | j + 1 => run_upd j (run_nxt F j (run_sim F f u g j) g)
      (f j (run_nxt F j (run_sim F f u g j) g, u j))

/-- The simulated past reads the uniform variables and the draws of the earlier stages. -/
theorem run_sim_congr (F : Fr n) (hm : StrictMono F.k) (f : ℕ → Run_HS l n κ × I → Run_Bk l κ)
    {u u' : ℕ → I} {g g' : Fin n → Site l → ℝ} (j : ℕ) (hu : ∀ i < j, u i = u' i)
    (hg : ∀ i : Fin n, (i : ℕ) < F.lo j → g i = g' i) :
    run_sim F f u g j = run_sim F f u' g' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := ih (fun i hi => hu i (by omega)) fun i hi =>
      hg i (hi.trans_le (run_lo_le F hm j))
    have h2 : run_nxt F j (run_sim F f u g j) g = run_nxt F j (run_sim F f u' g' j) g' := by
      rw [h1]
      refine Prod.ext rfl (funext fun i => ?_)
      simp only [run_nxt]
      split_ifs with a b
      · rfl
      · exact hg i b
      · rfl
    simp only [run_sim]
    rw [h2, hu j (Nat.lt_succ_self j)]

/-- A simulated past is truncated. -/
theorem run_sim_past (F : Fr n) (hm : StrictMono F.k) (f : ℕ → Run_HS l n κ × I → Run_Bk l κ)
    (u : ℕ → I) (g : Fin n → Site l → ℝ) (j : ℕ) :
    run_past F j (run_sim F f u g j) = run_sim F f u g j := by
  induction j with
  | zero => exact Prod.ext rfl (funext fun i => by simp [run_past, run_sim, Fr.lo])
  | succ j ih =>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h := congrFun (congrArg Prod.fst ih) i
      simp only [run_past] at h
      simp only [run_past, run_sim, run_upd, run_nxt]
      by_cases h1 : i = j
      · subst h1
        simp
      · by_cases h2 : i < j
        · simp [h1, h2.trans (Nat.lt_succ_self j)]
        · rw [ite_eq_right h2] at h
          simp [h1, ← h]
    · simp only [run_past, run_sim, run_upd, run_nxt]
      have hl := run_lo_le F hm j
      change (if (i : ℕ) < F.k j then _ else _) = _
      split_ifs
      · rfl
      · rfl
      · omega
      · rfl

/-- A simulated history before a correction is truncated. -/
theorem run_sim_cb (F : Fr n) (hm : StrictMono F.k) (f : ℕ → Run_HS l n κ × I → Run_Bk l κ)
    (u : ℕ → I) (g g' : Fin n → Site l → ℝ) (j : ℕ) :
    run_cb F j (run_nxt F j (run_sim F f u g j) g') = run_nxt F j (run_sim F f u g j) g' := by
  have h := run_sim_past F hm f u g j
  have hl := run_lo_le F hm j
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact congrFun (congrArg Prod.fst h) i
  · simp only [run_cb, run_nxt]
    split_ifs with a b
    · rfl
    · rfl
    · omega
    · rfl

/-- The simulated past is measurable. -/
theorem run_sim_meas (F : Fr n) {f : ℕ → Run_HS l n κ × I → Run_Bk l κ}
    (hf : ∀ j, Measurable (f j)) {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℕ → I}
    {g : Ω → Fin n → Site l → ℝ} (j : ℕ) (hu : ∀ i < j, Measurable fun ω => u ω i)
    (hg : Measurable g) : Measurable fun ω => run_sim F f (u ω) (g ω) j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have h1 : Measurable fun ω => run_nxt F j (run_sim F f (u ω) (g ω) j) (g ω) :=
      (run_nxt_meas F j).comp ((ih fun i hi => hu i (by omega)).prodMk hg)
    exact (run_upd_meas j).comp (h1.prodMk ((hf j).comp (h1.prodMk (hu j (Nat.lt_succ_self j)))))

variable [NeZero l]

/-- The allowed blocks depend on the history before the correction only. -/
theorem run_allowed_cb (F : Fr n) (hm : StrictMono F.k) (cell : ℕ → Site l → κ) (j : ℕ)
    {h h' : Run_HS l n κ} (H : run_cb F j h = run_cb F j h') (e : Run_Bk l κ) :
    run_allowed F cell j h e ↔ run_allowed F cell j h' e := by
  have h1 : ∀ i < j, h.1 i = h'.1 i := fun i hi => by
    have := congrFun (congrArg Prod.fst H) i
    simpa only [run_cb, hi, ite_true] using this
  have h2 : ∀ i : Fin n, (i : ℕ) < F.k j → h.2 i = h'.2 i := fun i hi => by
    have := congrFun (congrArg Prod.snd H) i
    simpa only [run_cb, hi, ite_true] using this
  have e : (run_hist cell h).pre F j = (run_hist cell h').pre F j :=
    run_pre_congr hm (fun _ _ => rfl) (fun i hi => funext fun q => by simp only [run_hist, h1 i hi])
      (fun i hi => funext fun q => by simp only [run_hist, h1 i hi]) h2
  unfold run_allowed
  rw [e]

/-! ### Laws of the past -/

/-- A family of laws of the pasts of a square: the draws of a stage are independent of its past,
the blocks are allowed. -/
structure Run_Fam (F : Fr n) (cell : ℕ → Site l → κ) (Q : ℕ → Measure (Run_HS l n κ)) :
    Prop where
  /-- Probability laws. -/
  prob : ∀ j, IsProbabilityMeasure (Q j)
  /-- The first past is trivial. -/
  zero : Q 0 = Measure.dirac 0
  /-- The draws of a stage are independent of its past. -/
  step : ∀ j ≤ F.N, (Q (j + 1)).map (run_cb F j) =
    ((Q j).prod (Measure.pi fun _ : Fin n => stdGauss (Site l))).map
      fun q => run_nxt F j q.1 q.2
  /-- The blocks are allowed. -/
  alw : ∀ j ≤ F.N, ∀ᵐ p ∂Q (j + 1),
    run_allowed F cell j (run_cb F j p) (p.1 j) ∧ p = run_past F (j + 1) p

/-- The seeds of the auxiliary run: one uniform variable at every node from the first join on. -/
def Run_U : Bool → Type
  | true => I
  | false => Unit

/-- The Borel structure of the seeds. -/
instance run_U_ms : ∀ b, MeasurableSpace (Run_U b)
  | true => inferInstanceAs (MeasurableSpace I)
  | false => inferInstanceAs (MeasurableSpace Unit)

/-- The spaces of the seeds are standard. -/
instance run_U_sb : ∀ b, StandardBorelSpace (Run_U b)
  | true => inferInstanceAs (StandardBorelSpace I)
  | false => inferInstanceAs (StandardBorelSpace Unit)

/-- The law of a seed. -/
def run_Um : ∀ b, Measure (Run_U b)
  | true => (volume : Measure I)
  | false => Measure.dirac ()

/-- The laws of the seeds are probability laws. -/
instance run_Um_prob : ∀ b, IsProbabilityMeasure (run_Um b)
  | true => inferInstanceAs (IsProbabilityMeasure (volume : Measure I))
  | false => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))

/-- The uniform variable of a seed. -/
def run_Ue : ∀ b, Run_U b → I
  | true => fun u => u
  | false => fun _ => 0

/-- The uniform variable is measurable. -/
theorem run_Ue_meas : ∀ b, Measurable (run_Ue b)
  | true => measurable_id
  | false => measurable_const


/-- A representation of the blocks of a family: they are functions of the history before the
correction and of an independent uniform variable, with allowed values everywhere. -/
theorem run_rep [Fintype κ] {F : Fr n} (hm : StrictMono F.k) {cell : ℕ → Site l → κ}
    {Q : ℕ → Measure (Run_HS l n κ)} (hQ : Run_Fam F cell Q) :
    ∃ f : ℕ → Run_HS l n κ × I → Run_Bk l κ, (∀ j, Measurable (f j)) ∧
      (∀ j p u, run_allowed F cell j p (f j (p, u))) ∧
      ∀ j ≤ F.N, Q (j + 1) = (((Q (j + 1)).map (run_cb F j)).prod (volume : Measure I)).map
        fun q => run_upd j q.1 (f j q) := by
  classical
  have := hQ.prob
  have key : ∀ j, ∃ f : Run_HS l n κ × I → Run_Bk l κ, Measurable f ∧
      (∀ p u, run_allowed F cell j p (f (p, u))) ∧
      (j ≤ F.N → Q (j + 1) = (((Q (j + 1)).map (run_cb F j)).prod (volume : Measure I)).map
        fun q => run_upd j q.1 (f q)) := by
    intro j
    have hcb := run_cb_meas (l := l) (κ := κ) F j
    have he : Measurable fun p : Run_HS l n κ => p.1 j :=
      (measurable_pi_apply j).comp measurable_fst
    have : IsProbabilityMeasure ((Q (j + 1)).map (run_cb F j)) :=
      (Measure.isProbabilityMeasure_map_iff hcb.aemeasurable).2 inferInstance
    obtain ⟨f₀, hf₀, hf₀l⟩ := (condDistrib (fun p : Run_HS l n κ => p.1 j) (run_cb F j)
      (Q (j + 1))).exists_measurable_map_eq_unitInterval
    have hS := run_allowed_meas (κ := κ) F hm cell j
    have hown : Measurable fun q : Run_HS l n κ × I => fun i =>
        (ownV ((run_hist cell q.1).pre F j) (cell j) i, (0 : Matrix (Site l) (Site l) ℝ)) :=
      Measurable.of_eval fun i => ((run_ownV_meas F hm cell j (cell j) i).comp
        measurable_fst).prodMk measurable_const
    have hf0 : Measurable fun q : Run_HS l n κ × I => f₀ q.1 q.2 := hf₀
    let f : Run_HS l n κ × I → Run_Bk l κ := fun q =>
      if run_allowed F cell j q.1 (f₀ q.1 q.2) then f₀ q.1 q.2 else fun i =>
        (ownV ((run_hist cell q.1).pre F j) (cell j) i, 0)
    have hf : Measurable f := Measurable.ite ((measurable_fst.prodMk hf0) hS) hf0 hown
    refine ⟨f, hf, fun p u => ?_, fun hj => ?_⟩
    · by_cases h : run_allowed F cell j p (f₀ p u)
      · simp only [f, h, ite_true]
      · simp only [f, h, ite_false]
        exact run_allowed_own F cell j p
    · have h1 : (Q (j + 1)).map (fun p => (run_cb F j p, p.1 j)) =
          (((Q (j + 1)).map (run_cb F j)).prod (volume : Measure I)).map
            fun q => (q.1, f₀ q.1 q.2) := by
        rw [← compProd_map_condDistrib hcb.aemeasurable he.aemeasurable]
        ext T hT
        rw [Measure.compProd_apply hT, Measure.map_apply (measurable_fst.prodMk hf0) hT,
          Measure.prod_apply ((measurable_fst.prodMk hf0) hT)]
        refine lintegral_congr fun p => ?_
        have hp : Measurable (f₀ p) := hf₀.comp measurable_prodMk_left
        rw [← hf₀l p, Measure.map_apply hp (measurable_prodMk_left hT)]
        rfl
      have h2 : ∀ᵐ q ∂((Q (j + 1)).map (run_cb F j)).prod (volume : Measure I),
          run_allowed F cell j q.1 (f₀ q.1 q.2) := by
        have a1 : ∀ᵐ r ∂(Q (j + 1)).map (fun p => (run_cb F j p, p.1 j)),
            run_allowed F cell j r.1 r.2 :=
          (ae_map_iff (hcb.prodMk he).aemeasurable hS).2
            ((hQ.alw j hj).mono fun p hp => hp.1)
        rw [h1] at a1
        exact ae_of_ae_map (measurable_fst.prodMk hf0).aemeasurable a1
      have hu := run_upd_meas (l := l) (n := n) (κ := κ) j
      calc Q (j + 1) = (Q (j + 1)).map fun p => run_upd j (run_cb F j p) (p.1 j) := by
            conv_lhs => rw [← Measure.map_id (μ := Q (j + 1))]
            refine Measure.map_congr ((hQ.alw j hj).mono fun p hp => ?_)
            exact hp.2.trans (run_past_succ F j p)
        _ = ((Q (j + 1)).map (fun p => (run_cb F j p, p.1 j))).map
            fun q => run_upd j q.1 q.2 := (Measure.map_map hu (hcb.prodMk he)).symm
        _ = (((Q (j + 1)).map (run_cb F j)).prod (volume : Measure I)).map
            fun q => run_upd j q.1 (f₀ q.1 q.2) := by
            rw [h1, Measure.map_map hu (measurable_fst.prodMk hf0)]
            rfl
        _ = _ := by
            refine Measure.map_congr (h2.mono fun q hq => ?_)
            simp only [f, hq, ite_true]
  choose f h1 h2 h3 using key
  exact ⟨f, h1, h2, h3⟩

omit [NeZero l] in
/-- The entries of a simulated past. -/
private theorem run_sim_val (F : Fr n)
    (f : ℕ → Run_HS l n κ × I → Run_Bk l κ) (u : ℕ → I) (g : Fin n → Site l → ℝ) (j : ℕ) :
    (∀ i < j, (run_sim F f u g j).1 i = f i (run_nxt F i (run_sim F f u g i) g, u i)) ∧
      ∀ i : Fin n, (i : ℕ) < F.lo j → (run_sim F f u g j).2 i = g i := by
  induction j with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi =>
      absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [run_sim, run_upd]
      by_cases h : i = j
      · subst h
        simp
      · rw [ite_eq_right h]
        exact ih.1 i (by omega)
    · simp only [run_sim, run_upd, run_nxt]
      have hi' : (i : ℕ) < F.k j := hi
      split_ifs with h
      · exact ih.2 i h
      · rfl

/-- **Acceptance sets of one square.** For a family of laws of the pasts of a square there are
sets of histories before the corrections such that, after an accepted history, the next history is
rejected with probability at most `r`, and the terminal property holds after the last one. -/
theorem run_good [Fintype κ] {F : Fr n} {cY Cc r : ℝ} (hF : F.OK cY) {W : HistProp l n}
    (hW : PastProp F W) (hrun : FreshRun l F Cc r W) {cell : ℕ → Site l → κ}
    (hgeo : ∀ j ≤ F.N, ∀ h : Hist l n κ, CellGeom (h.pre F j) (cell j) Cc)
    {Q : ℕ → Measure (Run_HS l n κ)} (hQ : Run_Fam F cell Q) :
    ∃ Good : ℕ → Set (Run_HS l n κ), (∀ j, MeasurableSet (Good j)) ∧
      (∀ j ≤ F.N, ∀ᵐ p ∂Q j, (∀ i, i + 1 = j → run_cb F i p ∈ Good i) →
        (Measure.pi fun _ : Fin n => stdGauss (Site l)) {g | run_nxt F j p g ∉ Good j} ≤
          ENNReal.ofReal r) ∧
      ∀ᵐ p ∂Q (F.N + 1), run_cb F F.N p ∈ Good F.N → W κ (run_hist cell p) F.N := by
  classical
  have hm : StrictMono F.k := hF.2.2.2.2.1
  have hkn : F.k F.N ≤ n := hF.2.2.2.2.2.1
  obtain ⟨f, hfm, hfa, hfQ⟩ := run_rep hm hQ
  have := hQ.prob
  have := run_std_prob (Site l)
  -- the auxiliary seeds
  let Ωu : Fin (n + 1) → Type := fun i => Run_U (decide (F.k 0 ≤ (i : ℕ)))
  let P : ∀ i, Measure (Ωu i) := fun i => run_Um (decide (F.k 0 ≤ (i : ℕ)))
  have hnode : ∀ j ≤ F.N, F.k j < n + 1 := fun j hj =>
    Nat.lt_succ_of_le ((hm.monotone hj).trans hkn)
  let uu : (∀ i, Ωu i) → ℕ → I := fun s j =>
    if h : F.k j < n + 1 then run_Ue _ (s ⟨F.k j, h⟩) else 0
  let c : StageCorr' l (GridSpace (Site l) n Ωu) κ :=
    ⟨cell, fun j ω q => (f j (run_nxt F j (run_sim F f (uu ω.1) ω.2.1 j) ω.2.1, uu ω.1 j) q).1,
      fun j ω q => (f j (run_nxt F j (run_sim F f (uu ω.1) ω.2.1 j) ω.2.1, uu ω.1 j) q).2⟩
  have hpre : ∀ j (ω : GridSpace (Site l) n Ωu), (histOf c ω).pre F j =
      (run_hist cell (run_nxt F j (run_sim F f (uu ω.1) ω.2.1 j) ω.2.1)).pre F j := by
    intro j ω
    have h := run_sim_val F f (uu ω.1) ω.2.1 j
    refine run_pre_congr hm (fun _ _ => rfl) (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
    · funext q
      simp only [run_hist, run_nxt, h.1 i hi]
      rfl
    · funext q
      simp only [run_hist, run_nxt, h.1 i hi]
      rfl
    · simp only [run_hist, run_nxt]
      rw [ite_eq_left hi]
      split_ifs with h1
      · exact (h.2 i h1).symm
      · rfl
  -- measurability in the past
  have hsm : ∀ {Ω : Type} [MeasurableSpace Ω] (s : Ω → ∀ i, Ωu i) (g : Ω → Fin n → Site l → ℝ)
      (m j : ℕ), (∀ i : Fin (n + 1), (i : ℕ) ≤ m → Measurable fun ω => s ω i) →
      (∀ i : Fin n, (i : ℕ) < m → Measurable fun ω => g ω i) → F.k j ≤ m →
      Measurable (fun ω => run_nxt F j (run_sim F f (uu (s ω)) (g ω) j) (g ω)) ∧
        Measurable fun ω => uu (s ω) j := by
    intro Ω _ s g m j hs hg hj
    have hu : ∀ i ≤ j, Measurable fun ω => uu (s ω) i := by
      intro i hi
      simp only [uu]
      split_ifs with h
      · exact (run_Ue_meas _).comp (hs _ ((hm.monotone hi).trans hj))
      · exact measurable_const
    let g' : Ω → Fin n → Site l → ℝ := fun ω i => if (i : ℕ) < m then g ω i else 0
    have hg' : Measurable g' := by
      refine Measurable.of_eval fun i => ?_
      simp only [g']
      split_ifs with h
      · exact hg i h
      · exact measurable_const
    have e : ∀ ω, run_nxt F j (run_sim F f (uu (s ω)) (g ω) j) (g ω) =
        run_nxt F j (run_sim F f (uu (s ω)) (g' ω) j) (g' ω) := by
      intro ω
      have hlo := run_lo_le F hm j
      rw [run_sim_congr F hm f (g' := g' ω) j (fun _ _ => rfl) fun i hi =>
        (ite_eq_left (show (i : ℕ) < m by omega)).symm]
      refine Prod.ext rfl (funext fun i => ?_)
      simp only [run_nxt]
      split_ifs with a b
      · rfl
      · exact (ite_eq_left (show (i : ℕ) < m by omega)).symm
      · rfl
    simp only [e]
    exact ⟨(run_nxt_meas F j).comp ((run_sim_meas F hfm j (fun i hi => hu i hi.le) hg').prodMk
      hg'), hu j le_rfl⟩
  have hpast : ∀ {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)] (m : ℕ),
      (∀ i : Fin (n + 1), (i : ℕ) ≤ m →
        Measurable[gridPast m] fun ω : GridSpace (Site l) n Ωs => ω.1 i) ∧
      ∀ i : Fin n, (i : ℕ) < m →
        Measurable[gridPast m] fun ω : GridSpace (Site l) n Ωs => ω.2.1 i := by
    intro Ωs _ m
    exact ⟨fun i hi => Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)),
      fun i hi => Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))⟩
  have hclass : InClass F Cc c := by
    have hmeas : ∀ j, Measurable[gridPast (F.k j)] fun ω : GridSpace (Site l) n Ωu =>
        f j (run_nxt F j (run_sim F f (uu ω.1) ω.2.1 j) ω.2.1, uu ω.1 j) := by
      intro j
      let _ : MeasurableSpace (GridSpace (Site l) n Ωu) := gridPast (F.k j)
      obtain ⟨h1, h2⟩ := hsm (fun ω : GridSpace (Site l) n Ωu => ω.1) (fun ω => ω.2.1) (F.k j) j
        (hpast (F.k j)).1 (hpast (F.k j)).2 le_rfl
      exact (hfm j).comp (h1.prodMk h2)
    refine ⟨fun j i => ?_, fun j i => ?_, fun j ω _ => ?_, fun j ω hj => hgeo j hj _⟩
    · exact measurable_snd.comp ((measurable_pi_apply i).comp (hmeas j))
    · exact measurable_fst.comp ((measurable_pi_apply i).comp (hmeas j))
    · rw [hpre]
      exact hfa j _ _
  have hsub : ∀ i : Fin (n + 1), (i : ℕ) < F.k 0 → Subsingleton (Ωu i) := by
    intro i hi
    have h : decide (F.k 0 ≤ (i : ℕ)) = false := decide_eq_false (by omega)
    change Subsingleton (Run_U (decide (F.k 0 ≤ (i : ℕ))))
    rw [h]
    exact inferInstanceAs (Subsingleton Unit)
  let Ω := GridSpace (Site l) n (extS Ωu)
  let μ : Measure Ω := gridMeasure fun i => (P i).prod (gaussianReal 0 1)
  obtain ⟨Start, T, -, hSt, hSr, hSd, hT⟩ := hrun Ωu P κ hsub
  obtain ⟨hTm, hTd, hTr, hTW⟩ := hT c hclass
  -- the simulated histories on the extended space
  let γ : Measure (Fin n → Site l → ℝ) := Measure.pi fun _ : Fin n => stdGauss (Site l)
  have hμ : IsProbabilityMeasure μ := run_grid_prob _
  let ue : Ω → ℕ → I := fun ω => uu fun i => (ω.1 i).1
  let S : ℕ → Ω → Run_HS l n κ := fun j ω => run_sim F f (ue ω) ω.2.1 j
  let B : ℕ → Ω → Run_HS l n κ := fun j ω => run_nxt F j (S j ω) ω.2.1
  let R : ℕ → Set Ω := stageReached Start (T c)
  have hBm' : ∀ j m, F.k j ≤ m → Measurable[gridPast m] (B j) ∧
      Measurable[gridPast m] fun ω => ue ω j := by
    intro j m hj
    let _ : MeasurableSpace Ω := gridPast m
    exact hsm (fun ω : Ω => fun i => (ω.1 i).1) (fun ω => ω.2.1) m j
      (fun i hi => measurable_fst.comp ((hpast m).1 i hi)) (hpast m).2 hj
  have hSm' : ∀ j m, F.k j ≤ m → Measurable[gridPast m] (S (j + 1)) := by
    intro j m hj
    obtain ⟨h1, h2⟩ := hBm' j m hj
    let _ : MeasurableSpace Ω := gridPast m
    exact (run_upd_meas j).comp (h1.prodMk ((hfm j).comp (h1.prodMk h2)))
  have hBm : ∀ j, Measurable (B j) := fun j => (hBm' j _ le_rfl).1.mono (gridPast_le _) le_rfl
  have hum : ∀ j, Measurable fun ω => ue ω j := fun j =>
    (hBm' j _ le_rfl).2.mono (gridPast_le _) le_rfl
  have hSm : ∀ j, Measurable (S j) := by
    intro j
    cases j with
    | zero => exact measurable_const
    | succ j => exact (hSm' j _ le_rfl).mono (gridPast_le _) le_rfl
  have hRm' : ∀ j ≤ F.N, MeasurableSet[gridPast (F.k j)] (R j) := by
    intro j
    induction j with
    | zero => exact fun _ => hSt
    | succ j ih =>
      intro hj
      exact (gridPast_mono (hm (Nat.lt_succ_self j)).le _ (ih (by omega))).inter (hTm j hj)
  have hRm : ∀ j ≤ F.N, MeasurableSet (R j) := fun j hj => gridPast_le _ _ (hRm' j hj)
  -- the reached events do not read the draws from the join on and the seeds at the join
  have hRinv : ∀ j ≤ F.N, ∀ ω ω' : Ω, (∀ i : Fin n, (i : ℕ) < F.k j → ω.2.1 i = ω'.2.1 i) →
      (∀ i : Fin (n + 1), (i : ℕ) < F.k j → ω.1 i = ω'.1 i) → (ω ∈ R j ↔ ω' ∈ R j) := by
    intro j
    induction j with
    | zero => exact fun _ ω ω' h _ => hSd ω ω' h
    | succ j ih =>
      intro hj ω ω' h1 h2
      have hk := hm (Nat.lt_succ_self j)
      exact and_congr (ih (by omega) ω ω' (fun i hi => h1 i (hi.trans hk)) fun i hi =>
        h2 i (hi.trans hk)) (hTd j hj ω ω' h1 fun i hi => h2 i (hi.trans_lt hk))
  -- the laws of the simulated histories
  have hdraw : ∀ (j : ℕ) (R' : Set Ω), MeasurableSet R' →
      (∀ (ω : Ω) (g : Fin n → Site l → ℝ), ((ω.1, (fun i => if (i : ℕ) < F.lo j then ω.2.1 i
        else g i), ω.2.2) : Ω) ∈ R' ↔ ω ∈ R') →
      (μ.restrict R').map (B j) = (((μ.restrict R').map (S j)).prod γ).map
        fun q => run_nxt F j q.1 q.2 := by
    intro j R' hR' hinv
    refine run_indep (run_grid_draw _ (F.lo j)) hR' hinv (hSm j) (hBm j) (run_nxt_meas F j) ?_
    intro ω g
    have h1 : S j ((ω.1, (fun i => if (i : ℕ) < F.lo j then ω.2.1 i else g i), ω.2.2) : Ω) =
        S j ω := run_sim_congr F hm f j (fun _ _ => rfl) fun i hi => ite_eq_left hi
    refine Prod.ext (show (S j _).1 = (S j ω).1 from congrArg Prod.fst h1)
      (funext fun i => ?_)
    simp only [B, run_nxt, h1]
    split_ifs <;> rfl
  have hUe : ∀ j ≤ F.N, ∀ h : F.k j < n + 1, ((P ⟨F.k j, h⟩).prod (gaussianReal 0 1)).map
      (fun s => run_Ue _ s.1) = (volume : Measure I) := by
    intro j hj h
    have h1 : decide (F.k 0 ≤ F.k j) = true := decide_eq_true (hm.monotone (Nat.zero_le j))
    have h2 : ∀ b, b = true → ((run_Um b).prod (gaussianReal 0 1)).map
        (fun s => run_Ue b s.1) = (volume : Measure I) := by
      rintro _ rfl
      exact (measurePreserving_fst (μ := (volume : Measure I)) (ν := gaussianReal 0 1)).map_eq
    exact h2 _ h1
  have hseed : ∀ j ≤ F.N, ∀ R' : Set Ω, MeasurableSet R' →
      (∀ ω ω' : Ω, ω.2 = ω'.2 → (∀ i : Fin (n + 1), (i : ℕ) ≠ F.k j → ω.1 i = ω'.1 i) →
        (ω ∈ R' ↔ ω' ∈ R')) →
      (μ.restrict R').map (S (j + 1)) = (((μ.restrict R').map (B j)).prod
        (volume : Measure I)).map fun q => run_upd j q.1 (f j q) := by
    intro j hj R' hR' hinv
    have h := hnode j hj
    have hUm : Measurable fun s : extS Ωu ⟨F.k j, h⟩ => run_Ue _ s.1 :=
      (run_Ue_meas _).comp measurable_fst
    have hΨ : Measurable fun q : Run_HS l n κ × I => run_upd j q.1 (f j q) :=
      (run_upd_meas j).comp (measurable_fst.prodMk (hfm j))
    have hfin : IsFiniteMeasure ((μ.restrict R').map (B j)) := inferInstance
    rw [← hUe j hj h]
    conv_rhs => rw [← Measure.map_id (μ := (μ.restrict R').map (B j))]
    rw [Measure.map_prod_map _ _ measurable_id hUm, Measure.map_map hΨ
      (measurable_id.prodMap hUm)]
    refine run_indep (run_grid_seed (fun i => (P i).prod (gaussianReal 0 1)) ⟨F.k j, h⟩) hR'
      (fun ω s => hinv _ _ rfl fun i hi => Function.update_of_ne (fun h' => hi
        (congrArg Fin.val h')) _ _) (hBm j) (hSm (j + 1))
      (hΨ.comp (measurable_id.prodMap hUm)) ?_
    intro ω s
    have h1 : ∀ i < j, ue ((Function.update ω.1 ⟨F.k j, h⟩ s, ω.2) : Ω) i = ue ω i := by
      intro i hi
      simp only [ue, uu]
      split_ifs with h'
      · have hne : (⟨F.k i, h'⟩ : Fin (n + 1)) ≠ ⟨F.k j, h⟩ := fun h'' =>
          (hm hi).ne (congrArg Fin.val h'')
        rw [Function.update_of_ne hne]
      · rfl
    have h2 : ue ((Function.update ω.1 ⟨F.k j, h⟩ s, ω.2) : Ω) j = run_Ue _ s.1 := by
      simp only [ue, uu]
      rw [dite_eq_left h, Function.update_self]
    have h3 : B j ((Function.update ω.1 ⟨F.k j, h⟩ s, ω.2) : Ω) = B j ω :=
      congrArg (fun p => run_nxt F j p ω.2.1) (run_sim_congr F hm f j h1 fun _ _ => rfl)
    change run_upd j (B j _) (f j (B j _, ue _ j)) = _
    rw [h2, h3]
    rfl
  have hlaw : ∀ j ≤ F.N + 1, μ.map (S j) = Q j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hQ.zero]
      change μ.map (fun _ => 0) = _
      rw [Measure.map_const, measure_univ, one_smul]
    | succ j ih =>
      intro hj
      have hj' : j ≤ F.N := by omega
      have h1 := hdraw j Set.univ MeasurableSet.univ fun _ _ => Iff.rfl
      have h2 := hseed j hj' Set.univ MeasurableSet.univ fun _ _ _ _ => Iff.rfl
      rw [Measure.restrict_univ, ih (by omega), ← hQ.step j hj'] at h1
      rw [Measure.restrict_univ, h1, ← hfQ j hj'] at h2
      exact h2
  -- the accepted sets
  have hlam : ∀ j, (μ.restrict (R j)).map (B j) ≪ μ.map (B j) := fun j =>
    Measure.restrict_le_self.absolutelyContinuous.map (hBm j)
  choose Good hGm hG0 hGa using fun j => run_dens _ _ (hlam j)
  have hAC : ∀ j ≤ F.N, (Q (j + 1)).restrict {p | run_cb F j p ∈ Good j} ≪
      (μ.restrict (R j)).map (S (j + 1)) := by
    intro j hj
    have hΨ : Measurable fun q : Run_HS l n κ × I => run_upd j q.1 (f j q) :=
      (run_upd_meas j).comp (measurable_fst.prodMk (hfm j))
    have hcG : MeasurableSet {p | run_cb F j p ∈ Good j} := run_cb_meas F j (hGm j)
    have h1 := hseed j hj (R j) (hRm j hj) fun ω ω' h2 h1 => hRinv j hj ω ω'
      (fun i _ => by rw [h2]) fun i hi => h1 i hi.ne
    have h2 := hseed j hj Set.univ MeasurableSet.univ fun _ _ _ _ => Iff.rfl
    rw [Measure.restrict_univ, hlaw (j + 1) (by omega)] at h2
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [h1, Measure.map_apply hΨ hA] at h0
    rw [Measure.restrict_apply hA, h2, Measure.map_apply hΨ (hA.inter hcG)]
    have h3 : (((μ.map (B j)).restrict (Good j)).prod (volume : Measure I))
        ((fun q : Run_HS l n κ × I => run_upd j q.1 (f j q)) ⁻¹' A) = 0 :=
      ((hGa j).prod Measure.AbsolutelyContinuous.rfl) h0
    have h4 : ((μ.map (B j)).restrict (Good j)).prod (volume : Measure I) =
        ((μ.map (B j)).prod (volume : Measure I)).restrict (Good j ×ˢ Set.univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [h4, Measure.restrict_apply (hΨ hA)] at h3
    have h5 : ∀ᵐ p ∂μ.map (B j), run_cb F j p = p := by
      refine (ae_map_iff (hBm j).aemeasurable
        (measurableSet_eq_fun (run_cb_meas F j) measurable_id)).2 (ae_of_all _ fun ω => ?_)
      exact run_sim_cb F hm f _ _ _ j
    have h6 : ∀ᵐ q ∂(μ.map (B j)).prod (volume : Measure I), run_cb F j q.1 = q.1 :=
      Measure.quasiMeasurePreserving_fst.ae h5
    refine measure_mono_null (fun q hq => ?_) (measure_union_null h3 (ae_iff.1 h6))
    by_cases hc : run_cb F j q.1 = q.1
    · refine Or.inl ⟨hq.1, ?_, Set.mem_univ _⟩
      have := hq.2
      rwa [Set.mem_ofPred_eq, run_cb_upd, hc] at this
    · exact Or.inr hc
  have hrejB : ∀ j, μ (R j ∩ {ω | B j ω ∉ Good j}) = 0 := by
    intro j
    have h := hG0 j
    rw [Measure.map_apply (hBm j) (hGm j).compl, Measure.restrict_apply
      (hBm j (hGm j).compl), Set.inter_comm] at h
    exact h
  refine ⟨Good, hGm, fun j hj => ?_, ?_⟩
  · cases j with
    | zero =>
      have hms : MeasurableSet {g : Fin n → Site l → ℝ | run_nxt F 0 0 g ∉ Good 0} :=
        ((run_nxt_meas F 0).comp measurable_prodMk_left) (hGm 0).compl
      have h1 : γ {g | run_nxt F 0 0 g ∉ Good 0} = μ {ω | B 0 ω ∉ Good 0} := by
        have h2 : MeasurePreserving (fun ω : Ω => ω.2.1) μ γ :=
          measurePreserving_fst.comp measurePreserving_snd
        rw [← h2.measure_preimage hms.nullMeasurableSet]
        rfl
      have h2 : μ {ω | B 0 ω ∉ Good 0} ≤ ENNReal.ofReal r := by
        have h3 : {ω | B 0 ω ∉ Good 0} ⊆ (R 0 ∩ {ω | B 0 ω ∉ Good 0}) ∪ Startᶜ := by
          intro ω hω
          by_cases h : ω ∈ Start
          · exact Or.inl ⟨h, hω⟩
          · exact Or.inr h
        refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
        rw [hrejB 0, zero_add, prob_compl_eq_one_sub (gridPast_le _ _ hSt)]
        rw [tsub_le_iff_right]
        have h4 : μ Start = ENNReal.ofReal (μ.real Start) := (ofReal_measureReal).symm
        rw [h4]
        rcases le_or_gt 0 r with hr | hr
        · rw [← ENNReal.ofReal_add hr measureReal_nonneg, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        · have : μ.real Start ≤ 1 := measureReal_le_one
          linarith
      rw [hQ.zero]
      have h5 : ∀ᵐ p ∂(Measure.dirac (0 : Run_HS l n κ)),
          γ {g | run_nxt F 0 p g ∉ Good 0} ≤ ENNReal.ofReal r :=
        (ae_dirac_iff (measurableSet_le (measurable_measure_prodMk_left
          ((run_nxt_meas F 0) (hGm 0).compl)) measurable_const)).2 (h1.trans_le h2)
      exact h5.mono fun _ h _ => h
    | succ j =>
      have hj' : j ≤ F.N := by omega
      let lam : Measure (Run_HS l n κ) := (μ.restrict (R j)).map (S (j + 1))
      let β : Run_HS l n κ → ℝ≥0∞ := fun p => γ {g | run_nxt F (j + 1) p g ∉ Good (j + 1)}
      have hβm : Measurable β :=
        measurable_measure_prodMk_left ((run_nxt_meas F (j + 1)) (hGm (j + 1)).compl)
      have h1 : ∀ᵐ p ∂lam, β p ≤ ENNReal.ofReal r := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hβm fun A hA _ => ?_
        have hE : MeasurableSet[gridPast (F.k j)] (R j ∩ S (j + 1) ⁻¹' A) :=
          (hRm' j hj').inter (hSm' j _ le_rfl hA)
        have h2 := hdraw (j + 1) (R j ∩ S (j + 1) ⁻¹' A) (gridPast_le _ _ hE) (by
          intro ω g
          refine and_congr (hRinv j hj' _ _ (fun i hi => ite_eq_left hi) fun _ _ => rfl) ?_
          have h3 : S (j + 1) ((ω.1, (fun i => if (i : ℕ) < F.lo (j + 1) then ω.2.1 i else g i),
              ω.2.2) : Ω) = S (j + 1) ω :=
            run_sim_congr F hm f (j + 1) (fun _ _ => rfl) fun i hi => ite_eq_left hi
          rw [Set.mem_preimage, Set.mem_preimage, h3])
        have h3 : (μ.restrict (R j ∩ S (j + 1) ⁻¹' A)).map (S (j + 1)) = lam.restrict A := by
          rw [Measure.restrict_map (hSm (j + 1)) hA, Measure.restrict_restrict
            (hSm (j + 1) hA), Set.inter_comm]
        have h4 := congrArg (fun ν => ν (Good (j + 1))ᶜ) h2
        simp only [h3] at h4
        rw [Measure.map_apply (hBm (j + 1)) (hGm (j + 1)).compl,
          Measure.map_apply (run_nxt_meas F (j + 1)) (hGm (j + 1)).compl,
          Measure.prod_apply ((run_nxt_meas F (j + 1)) (hGm (j + 1)).compl),
          Measure.restrict_apply (hBm (j + 1) (hGm (j + 1)).compl)] at h4
        have h5 : ∫⁻ p in A, β p ∂lam =
            μ (B (j + 1) ⁻¹' (Good (j + 1))ᶜ ∩ (R j ∩ S (j + 1) ⁻¹' A)) := h4.symm
        rw [h5, setLIntegral_const]
        have h6 : B (j + 1) ⁻¹' (Good (j + 1))ᶜ ∩ (R j ∩ S (j + 1) ⁻¹' A) ⊆
            ((R j ∩ S (j + 1) ⁻¹' A) ∩ stageRej Start (T c) j) ∪
              (R (j + 1) ∩ {ω | B (j + 1) ω ∉ Good (j + 1)}) := by
          rintro ω ⟨hω1, hω2⟩
          by_cases h : ω ∈ T c j
          · exact Or.inr ⟨⟨hω2.1, h⟩, hω1⟩
          · exact Or.inl ⟨hω2, hω2.1, h⟩
        refine (measure_mono h6).trans ((measure_union_le _ _).trans ?_)
        rw [hrejB (j + 1), add_zero]
        refine (hTr j hj _ hE).trans (le_of_eq ?_)
        congr 1
        rw [Measure.map_apply (hSm (j + 1)) hA, Measure.restrict_apply (hSm (j + 1) hA),
          Set.inter_comm]
      have h2 := (ae_restrict_iff' (run_cb_meas F j (hGm j))).1 ((hAC j hj').ae_le h1)
      exact h2.mono fun p hp h => hp (h j rfl)
  · have h1 : ∀ᵐ ω ∂μ.restrict (R F.N), W κ (run_hist cell (S (F.N + 1) ω)) F.N := by
      rw [ae_restrict_iff' (hRm F.N le_rfl)]
      filter_upwards [hTW F.N le_rfl] with ω hω h
      refine hW κ (histOf c (prE ω)) (run_hist cell (S (F.N + 1) ω)) ⟨fun _ _ => rfl,
        fun j hj => ?_, fun j hj => ?_, fun i hi => ?_⟩ (hω h)
      · funext q
        have h2 := (run_sim_val F f (ue ω) ω.2.1 (F.N + 1)).1 j (Nat.lt_succ_of_le hj)
        change _ = ((S (F.N + 1) ω).1 j q).1
        rw [h2]
        rfl
      · funext q
        have h2 := (run_sim_val F f (ue ω) ω.2.1 (F.N + 1)).1 j (Nat.lt_succ_of_le hj)
        change _ = ((S (F.N + 1) ω).1 j q).2
        rw [h2]
        rfl
      · exact ((run_sim_val F f (ue ω) ω.2.1 (F.N + 1)).2 i hi).symm
    exact (ae_restrict_iff' (run_cb_meas F F.N (hGm F.N))).1 ((hAC F.N le_rfl).ae_le
      (run_ae_map (p := fun p => W κ (run_hist cell p) F.N) _ (hSm (F.N + 1)) h1))

end Anderson2D.Assign
