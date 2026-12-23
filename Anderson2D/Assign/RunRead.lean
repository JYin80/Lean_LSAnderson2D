module

public import Anderson2D.Assign.RunTable
public import Anderson2D.Assign.RunLaw
public import Anderson2D.Assign.RunPos
public import Anderson2D.Assign.RunProc
public import Mathlib.Probability.Distributions.Uniform

/-!
# The reference space of the assignment

One Gaussian vector and one displacement for every position. The draws of the host and of the
squares are read from it, the table of §27.3 gives the histories of the squares, and the local runs
give the sets of accepted histories.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists
open scoped ENNReal ComplexOrder

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ} {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]

/-- The coordinates of a position: a step and a site of the host or of a square. -/
abbrev Run_Ix (L np n : ℕ) : Type := Fin n × (Site L ⊕ Site np)

/-- The value of a position: the assigned vector and the displacement. -/
abbrev Run_Z (L np n : ℕ) : Type := (Run_Ix L np n → ℝ) × (Run_Ix L np n → ℝ)

/-- The states: a value for every position of every stage. -/
abbrev Run_St (L k np n : ℕ) (I : Type) (N : ℕ) : Type :=
  Fin (N + 1) × Run_Pos k I → Run_Z L np n

/-- The stage of a step, the last stage for the steps after the last join. -/
def run_stg (F : Fr n) (i : Fin n) : Fin (F.N + 1) :=
  ⟨((Finset.range F.N).filter fun j => F.k j ≤ i).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)⟩

/-- The tile of a site. -/
def run_tile (k : ℕ) [NeZero k] (x : Site L) : Tl k := by
  classical exact if h : ∃ a : Tl k, InTile L k a x then h.choose else (0, 0)

/-- The draws of the host in a state. -/
def run_gG (F : Fr n) (z : Run_St L k np n I F.N) : Fin n → Site L → ℝ :=
  fun i x => (z (run_stg F i, Sum.inl (Sum.inl (run_tile k x)))).1 (i, Sum.inl x)

/-- The displacement of the host in a state. -/
def run_gD (F : Fr n) (z : Run_St L k np n I F.N) : Fin n → Site L → ℝ :=
  fun i x => (z (run_stg F i, Sum.inl (Sum.inl (run_tile k x)))).2 (i, Sum.inl x)

/-- The position and the coordinate that a square reads at a step and a site: the shared draw on
the window of a primary square, an own draw elsewhere. -/
def run_src (L k np n : ℕ) [NeZero L] [NeZero np] [NeZero k] {I : Type} (u : Tl k ⊕ I)
    (q : Fin n × Site np) : Run_Pos k I × Run_Ix L np n := by
  classical exact
  match u with
  | Sum.inl a => if h : ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = q.2 then
      (Sum.inl (Sum.inl (run_tile k h.choose)), (q.1, Sum.inl h.choose))
      else (Sum.inl (Sum.inr a), (q.1, Sum.inr q.2))
  | Sum.inr i => (Sum.inr i, (q.1, Sum.inr q.2))

/-- The draws of a square in a state. -/
def run_rd (F : Fr n) (z : Run_St L k np n I F.N) (u : Tl k ⊕ I) : Fin n → Site np → ℝ :=
  fun i y => (z (run_stg F i, (run_src L k np n u (i, y)).1)).1 (run_src L k np n u (i, y)).2

/-! ### Stages -/

omit [NeZero L] [NeZero np] [NeZero k] [Fintype I] in
/-- A step before the join `j` belongs to a stage up to `j`. -/
theorem run_stg_le {F : Fr n} (hm : StrictMono F.k) {i : Fin n} {j : ℕ} (hi : (i : ℕ) < F.k j) :
    (run_stg F i : ℕ) ≤ j := by
  have h : (Finset.range F.N).filter (fun j => F.k j ≤ i) ⊆ Finset.range j := by
    intro j' hj'
    have h1 := (Finset.mem_filter.1 hj').2
    exact Finset.mem_range.2 (hm.lt_iff_lt.1 (h1.trans_lt hi))
  exact (Finset.card_le_card h).trans (Finset.card_range j).le

/-- A step from the start of the stage `j` on belongs to a stage from `j` on. -/
theorem run_stg_ge {F : Fr n} (hm : StrictMono F.k) {i : Fin n} {j : ℕ} (hj : j ≤ F.N)
    (hi : F.lo j ≤ i) : j ≤ (run_stg F i : ℕ) := by
  have h : Finset.range j ⊆ (Finset.range F.N).filter (fun j => F.k j ≤ i) := by
    intro j' hj'
    have h1 := Finset.mem_range.1 hj'
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    cases j with
    | zero => omega
    | succ j => exact (hm.monotone (Nat.lt_succ_iff.1 h1)).trans hi
  exact (Finset.card_range j).symm.le.trans (Finset.card_le_card h)

/-- A step before the start of the stage `j` belongs to an earlier stage. -/
theorem run_stg_lt {F : Fr n} (hm : StrictMono F.k) {i : Fin n} {j : ℕ}
    (hi : (i : ℕ) < F.lo j) : (run_stg F i : ℕ) < j := by
  cases j with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ j => exact Nat.lt_succ_of_le (run_stg_le hm hi)

/-- The tile of a site contains the site. -/
theorem run_tile_mem (hk : 4 ≤ k) (x : Site L) : InTile L k (run_tile k x) x := by
  have h := resid_exists_tile hk x
  rw [run_tile, dite_eq_left h]
  exact h.choose_spec

/-- The tile of a site is unique. -/
theorem run_tile_eq (hk : 4 ≤ k) {a : Tl k} {x : Site L} (h : InTile L k a x) :
    run_tile k x = a := resid_tile_unique (run_tile_mem hk x) h

omit [Fintype I] in
/-- A primary square reads the shared draws on its window. -/
theorem run_rd_emb {C : Run_Cfg L k np n κ I} (hC : C.OK) (z : Run_St L k np n I C.F.N) (a : Tl k)
    (i : Fin n) (x : Site L) (hx : Host.inWindow L k (ix a) x) :
    run_rd C.F z (Sum.inl a) i (Host.primEmb L k np (ix a) x) = run_gG C.F z i x := by
  have h : ∃ x', Host.inWindow L k (ix a) x' ∧
      Host.primEmb L k np (ix a) x' = Host.primEmb L k np (ix a) x := ⟨x, hx, rfl⟩
  have h1 : run_src L k np n (Sum.inl a : Tl k ⊕ I) (i, Host.primEmb L k np (ix a) x) =
      (Sum.inl (Sum.inl (run_tile k x)), (i, Sum.inl x)) := by
    have h2 : h.choose = x := Host.primEmb_injOn hC.hk hC.hkL hC.hnp (ix a) h.choose_spec.1 hx
      h.choose_spec.2
    simp only [run_src]
    rw [dite_eq_left h, h2]
  simp only [run_rd, run_gG, h1]

omit [Fintype I] in
/-- The positions that a square reads: the tiles at distance at most one and its private sites, or
its own position. -/
theorem run_src_pos (hk : 4 ≤ k) (u : Tl k ⊕ I) (q : Fin n × Site np) :
    match u with
    | Sum.inl a => (∃ b, tdist a b ≤ 1 ∧
        (run_src L k np n (Sum.inl a : Tl k ⊕ I) q).1 = Sum.inl (Sum.inl b)) ∨
        (run_src L k np n (Sum.inl a : Tl k ⊕ I) q).1 = Sum.inl (Sum.inr a)
    | Sum.inr i => (run_src L k np n (Sum.inr i : Tl k ⊕ I) q).1 = Sum.inr i := by
  rcases u with a | i
  · simp only [run_src]
    split_ifs with h
    · exact Or.inl ⟨_, run_win_tdist hk h.choose_spec.1 (run_tile_mem hk _), rfl⟩
    · exact Or.inr rfl
  · rfl

omit [Fintype I] in
/-- Different sites of a square read different coordinates. -/
theorem run_src_inj (u : Tl k ⊕ I) : Function.Injective (run_src L k np n u) := by
  intro q q' h
  rcases u with a | i
  · simp only [run_src] at h
    split_ifs at h with h1 h2 h2
    · have h3 := Prod.ext_iff.1 (Prod.ext_iff.1 h).2
      have h4 : q.1 = q'.1 := h3.1
      have h5 : h1.choose = h2.choose := Sum.inl.inj h3.2
      exact Prod.ext h4 (h1.choose_spec.2.symm.trans ((congrArg _ h5).trans h2.choose_spec.2))
    · exact absurd (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2 Sum.inl_ne_inr
    · exact absurd (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2 Sum.inr_ne_inl
    · have h3 := Prod.ext_iff.1 (Prod.ext_iff.1 h).2
      exact Prod.ext h3.1 (Sum.inr.inj h3.2)
  · have h3 := Prod.ext_iff.1 (Prod.ext_iff.1 h).2
    exact Prod.ext h3.1 (Sum.inr.inj h3.2)

omit [Fintype I] in
/-- The draws of a square at a step read the positions of the stage of the step. -/
theorem run_rd_congr (F : Fr n) {z z' : Run_St L k np n I F.N} {u : Tl k ⊕ I} {i : Fin n}
    (h : ∀ y, (z (run_stg F i, (run_src L k np n u (i, y)).1)).1 =
      (z' (run_stg F i, (run_src L k np n u (i, y)).1)).1) :
    run_rd F z u i = run_rd F z' u i := by
  funext y
  simp only [run_rd, h y]

/-! ### Laws -/

/-- The law of the value of one position. -/
def run_r0 (L np n : ℕ) [NeZero L] [NeZero np] : Measure (Run_Z L np n) :=
  (stdGauss (Run_Ix L np n)).prod (mixLaw (Run_Ix L np n))

omit [NeZero L] [NeZero np] in
/-- The law of a displacement has mass one. -/
theorem run_mixLaw_prob (ι : Type) [Fintype ι] : IsProbabilityMeasure (mixLaw ι) := by
  have := run_std_prob ι
  refine ⟨?_⟩
  unfold mixLaw
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
  simp only [smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- The law of the value of a position has mass one. -/
instance run_r0_prob : IsProbabilityMeasure (run_r0 L np n) := by
  have := run_std_prob (Run_Ix L np n)
  have := run_mixLaw_prob (Run_Ix L np n)
  unfold run_r0
  infer_instance

/-- The reference law: independent positions. -/
abbrev run_ref (L k np n : ℕ) (I : Type) [Fintype I] (N : ℕ) [NeZero L] [NeZero np] :
    Measure (Run_St L k np n I N) :=
  Measure.pi fun _ : Fin (N + 1) × Run_Pos k I => run_r0 L np n

omit [NeZero L] [NeZero k] [Fintype I] in
/-- Independent standard Gaussians form independent standard vectors. -/
theorem run_curry_law : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Site np) ℝ)
    (Measure.infinitePi fun _ : Fin n × Site np => gaussianReal 0 1)
    (Measure.pi fun _ : Fin n => stdGauss (Site np)) := by
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  rw [Measure.infinitePi_map_curry fun (_ : Fin n) (_ : Site np) => gaussianReal 0 1]
  simp only [Measure.infinitePi_eq_pi]
  rfl

/-- Under the reference law the draws of a square are independent standard Gaussians. -/
theorem run_rd_law (F : Fr n) (u : Tl k ⊕ I) :
    MeasurePreserving (fun z : Run_St L k np n I F.N => run_rd F z u) (run_ref L k np n I F.N)
      (Measure.pi fun _ : Fin n => stdGauss (Site np)) := by
  have := run_std_prob (Run_Ix L np n)
  have := run_std_prob (Site np)
  let T := Fin (F.N + 1) × Run_Pos k I
  have h1 : MeasurePreserving (fun (z : Run_St L k np n I F.N) s => (z s).1)
      (run_ref L k np n I F.N) (Measure.pi fun _ : T => stdGauss (Run_Ix L np n)) := by
    have := run_mixLaw_prob (Run_Ix L np n)
    exact measurePreserving_pi _ _ fun _ => measurePreserving_fst
  have h2 : MeasurePreserving (MeasurableEquiv.curry T (Run_Ix L np n) ℝ).symm
      (Measure.pi fun _ : T => stdGauss (Run_Ix L np n))
      (Measure.infinitePi fun _ : T × Run_Ix L np n => gaussianReal 0 1) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [← Measure.infinitePi_map_curry_symm fun (_ : T) (_ : Run_Ix L np n) => gaussianReal 0 1]
    simp only [Measure.infinitePi_eq_pi]
    rfl
  let σ : Fin n × Site np → T × Run_Ix L np n := fun q =>
    ((run_stg F q.1, (run_src L k np n u q).1), (run_src L k np n u q).2)
  have hσ : Function.Injective σ := fun q q' h => run_src_inj u
    (Prod.ext (congrArg (fun t => t.1.2) h) (Prod.ext_iff.1 h).2)
  have h3 : MeasurePreserving (fun (w : T × Run_Ix L np n → ℝ) i => w (σ i))
      (Measure.infinitePi fun _ : T × Run_Ix L np n => gaussianReal 0 1)
      (Measure.infinitePi fun _ : Fin n × Site np => gaussianReal 0 1) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj hσ⟩
  exact run_curry_law.comp (h3.comp (h2.comp h1))

omit [NeZero L] [NeZero np] [NeZero k] [Fintype I] in
/-- The standardized endpoint of independent standard draws is a standard vector. -/
theorem run_stEnd_law {ι : Type} [Fintype ι] (F : Fr n) {j : ℕ} (hv : 0 < F.var j)
    (hp : 0 < F.𝔪) : MeasurePreserving (fun G : Fin n → ι → ℝ => F.stEnd j G)
      (Measure.pi fun _ : Fin n => stdGauss ι) (stdGauss ι) := by
  have := run_std_prob ι
  obtain ⟨h1, h2, -⟩ := stage_bridge (ι := ι) F j hv hp
  have h3 : MeasurePreserving ((fun G : Fin n → ι → ℝ => F.stEnd j G) ∘
      fun p : (Fin n → ι → ℝ) × (ι → ℝ) => F.stSet j p.1 p.2)
      ((Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι)) (stdGauss ι) := by
    rw [show ((fun G : Fin n → ι → ℝ => F.stEnd j G) ∘
      fun p : (Fin n → ι → ℝ) × (ι → ℝ) => F.stSet j p.1 p.2) = Prod.snd from
      funext fun p => h2 p.1 p.2]
    exact measurePreserving_snd
  refine ⟨run_stEnd_meas F j, ?_⟩
  have h4 := h3.map_eq
  rw [← Measure.map_map (run_stEnd_meas F j) h1.measurable, h1.map_eq] at h4
  exact h4

/-- The variance of a step is positive. -/
theorem run_step_pos (F : Fr n) (h : 1 ≤ F.𝔪) (i : Fin n) : 0 < F.g.stepVar (1 / F.𝔪) i := by
  have h1 : F.g.time i.castSucc < F.g.time i.succ := F.g.strictMono i.castSucc_lt_succ
  unfold GridNodes.stepVar remVar
  exact sub_pos.2 (mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (neg_lt_neg h1))
    (one_div_pos.2 (by linarith)))

/-- The variance of a stage through the last join is positive. -/
theorem run_var_pos {F : Fr n} {cY : ℝ} (hF : F.OK cY) {j : ℕ} (hj : j ≤ F.N) : 0 < F.var j := by
  obtain ⟨h1, -, -, -, hm, hkn, hk0, -⟩ := hF
  have hstep := run_step_pos F h1
  have hlo : F.lo j < F.k j := by
    cases j with
    | zero => exact hk0
    | succ j => exact hm (Nat.lt_succ_self j)
  have hn : F.lo j < n := hlo.trans_le ((hm.monotone hj).trans hkn)
  unfold Fr.var
  refine Finset.sum_pos' (fun i _ => ?_) ⟨⟨F.lo j, hn⟩, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (hstep i).le
    · exact le_rfl
  · rw [ite_eq_left ⟨le_rfl, hlo⟩]
    exact hstep _

/-! ### The table in a state -/

/-- The history of a square in the table of a state. -/
def run_H (C : Run_Cfg L k np n κ I) (mk : Finset (Tl k)) (z : Run_St L k np n I C.F.N)
    (u : Tl k ⊕ I) : Run_HS np n κ := run_h C mk (run_rd C.F z) (run_gD C.F z) u

omit [Fintype I] in
/-- The draws of a square are measurable in the state. -/
theorem run_rd_meas (F : Fr n) (u : Tl k ⊕ I) :
    Measurable fun z : Run_St L k np n I F.N => run_rd F z u :=
  Measurable.of_eval fun i => Measurable.of_eval fun y =>
    (measurable_pi_apply _).comp (measurable_fst.comp (measurable_pi_apply
      (run_stg F i, (run_src L k np n u (i, y)).1)))

omit [NeZero L] [NeZero np] [Fintype I] in
/-- The displacement is measurable in the state. -/
theorem run_gD_meas (F : Fr n) : Measurable fun z : Run_St L k np n I F.N => run_gD F z :=
  Measurable.of_eval fun i => Measurable.of_eval fun x =>
    (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply
      (run_stg F i, (Sum.inl (Sum.inl (run_tile k x)) : Run_Pos k I))))

omit [Fintype I] in
/-- The histories are measurable in the state. -/
theorem run_H_meas {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k)) (u : Tl k ⊕ I) :
    Measurable fun z : Run_St L k np n I C.F.N => run_H C mk z u :=
  run_h_meas C hC.mono mk (fun u => run_rd_meas C.F u) (run_gD_meas C.F) u

omit [Fintype I] in
/-- The past of a stage reads the positions of the earlier stages. -/
theorem run_H_past {C : Run_Cfg L k np n κ I} (hC : C.OK) (mk : Finset (Tl k)) (j : ℕ)
    {z z' : Run_St L k np n I C.F.N} (h : ∀ s, (s.1 : ℕ) < j → z s = z' s) (u : Tl k ⊕ I) :
    run_past C.F j (run_H C mk z u) = run_past C.F j (run_H C mk z' u) := by
  have hr : ∀ u, ∀ i : Fin n, (i : ℕ) < C.F.lo j → run_rd C.F z u i = run_rd C.F z' u i :=
    fun u i hi => run_rd_congr C.F fun y => by rw [h _ (run_stg_lt hC.mono hi)]
  have hD : ∀ i : Fin n, (i : ℕ) < C.F.lo j → run_gD C.F z i = run_gD C.F z' i := fun i hi => by
    funext x
    simp only [run_gD, h (run_stg C.F i, Sum.inl (Sum.inl (run_tile k x)))
      (run_stg_lt hC.mono hi)]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [run_past]
    split_ifs with hi
    · cases j with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ j => exact run_h_causal hC mk j hr hD u i (Nat.lt_succ_iff.1 hi)
    · rfl
  · simp only [run_past]
    split_ifs with hi
    · exact hr u i hi
    · rfl

/-- The probability space of the masks and the states: every mask has positive probability. -/
private theorem run_mask_law (M : Type) [Finite M] [Nonempty M] [MeasurableSpace M]
    [MeasurableSingletonClass M] : ∃ μ : Measure M, IsProbabilityMeasure μ ∧ ∀ m, μ {m} ≠ 0 := by
  classical
  have := Fintype.ofFinite M
  have hc : ((Finset.univ : Finset M).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 Finset.univ_nonempty)
  refine ⟨Measure.uniformOfFinset (Finset.univ : Finset M), ⟨?_⟩, fun m => ?_⟩
  · rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self hc (ENNReal.natCast_ne_top _)
  · rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ m)]
    exact ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

/-- The cells of a square. -/
abbrev run_cell (C : Run_Cfg L k np n κ I) (u : Tl k ⊕ I) : ℕ → Site np → κ :=
  fun j => C.cP j (C.tl u)

/-- **The accepted histories.** For every square there are sets of histories before the
corrections, the same for all masks, such that in the reference space the next history is rejected
with probability at most the rate of the square, and an accepted last history has the terminal
property. -/
theorem run_sets [Finite κ] {C : Run_Cfg L k np n κ I} (hC : C.OK) {cY Cc : ℝ}
    (hF : C.F.OK cY) (hgeo : ∀ j ≤ C.F.N, ∀ (a : Tl k) (h : Hist np n κ),
      CellGeom (h.pre C.F j) (C.cP j a) Cc)
    (Wu : Tl k ⊕ I → HistProp np n) (hW : ∀ u, PastProp C.F (Wu u)) (rr : Tl k ⊕ I → ℝ)
    (hrun : ∀ u, FreshRun np C.F Cc (rr u) (Wu u)) :
    ∃ Good : Tl k ⊕ I → ℕ → Set (Run_HS np n κ), (∀ u j, MeasurableSet (Good u j)) ∧
      (∀ mk u, ∀ j ≤ C.F.N, ∀ᵐ z ∂run_ref L k np n I C.F.N,
        (∀ i, i + 1 = j → run_cb C.F i (run_past C.F j (run_H C mk z u)) ∈ Good u i) →
        (Measure.pi fun _ : Fin n => stdGauss (Site np))
          {g | run_nxt C.F j (run_past C.F j (run_H C mk z u)) g ∉ Good u j} ≤
            ENNReal.ofReal (rr u)) ∧
      ∀ mk u, ∀ᵐ z ∂run_ref L k np n I C.F.N,
        run_cb C.F C.F.N (run_past C.F (C.F.N + 1) (run_H C mk z u)) ∈ Good u C.F.N →
          Wu u κ (run_hist (run_cell C u) (run_past C.F (C.F.N + 1) (run_H C mk z u))) C.F.N := by
  classical
  have := Fintype.ofFinite κ
  let _ : MeasurableSpace (Finset (Tl k)) := ⊤
  have : MeasurableSingletonClass (Finset (Tl k)) := ⟨fun _ => trivial⟩
  obtain ⟨μM, hμM, hpos⟩ := run_mask_law (Finset (Tl k))
  have := run_std_prob (Site np)
  let ρ := run_ref L k np n I C.F.N
  let μ := μM.prod ρ
  have key : ∀ u, ∃ Good : ℕ → Set (Run_HS np n κ), (∀ j, MeasurableSet (Good j)) ∧
      (∀ mk, ∀ j ≤ C.F.N, ∀ᵐ z ∂ρ,
        (∀ i, i + 1 = j → run_cb C.F i (run_past C.F j (run_H C mk z u)) ∈ Good i) →
        (Measure.pi fun _ : Fin n => stdGauss (Site np))
          {g | run_nxt C.F j (run_past C.F j (run_H C mk z u)) g ∉ Good j} ≤
            ENNReal.ofReal (rr u)) ∧
      ∀ mk, ∀ᵐ z ∂ρ,
        run_cb C.F C.F.N (run_past C.F (C.F.N + 1) (run_H C mk z u)) ∈ Good C.F.N →
          Wu u κ (run_hist (run_cell C u) (run_past C.F (C.F.N + 1) (run_H C mk z u))) C.F.N := by
    intro u
    let X : ℕ → Finset (Tl k) × Run_St L k np n I C.F.N → Run_HS np n κ :=
      fun j q => run_past C.F j (run_H C q.1 q.2 u)
    have hHm : Measurable fun q : Finset (Tl k) × Run_St L k np n I C.F.N => run_H C q.1 q.2 u :=
      measurable_from_prod_countable_right fun mk => run_H_meas hC mk u
    have hXm : ∀ j, Measurable (X j) := fun j => (run_past_meas C.F j).comp hHm
    have hback : ∀ j {p : Run_HS np n κ → Prop}, (∀ᵐ x ∂μ.map (X j), p x) →
        ∀ mk, ∀ᵐ z ∂ρ, p (run_past C.F j (run_H C mk z u)) := by
      intro j p hp mk
      have h1 := Measure.ae_ae_of_ae_prod (ae_of_ae_map (hXm j).aemeasurable hp)
      by_contra hc
      exact hpos mk (measure_mono_null (Set.singleton_subset_iff.2 hc) (ae_iff.1 h1))
    have hfam : Run_Fam C.F (run_cell C u) fun j => μ.map (X j) := by
      refine ⟨fun j => (Measure.isProbabilityMeasure_map_iff (hXm j).aemeasurable).2
        inferInstance, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have h : X 0 = fun _ => 0 := by
          funext q
          exact Prod.ext rfl (funext fun i => by simp [X, run_past, Fr.lo])
        rw [h, Measure.map_const, measure_univ, one_smul]
      · -- the positions from the stage `j` on are refreshed
        let T := Fin (C.F.N + 1) × Run_Pos k I
        have hΘ : MeasurePreserving (fun q : (Finset (Tl k) × Run_St L k np n I C.F.N) ×
            Run_St L k np n I C.F.N => ((q.1.1, fun s : T => if (s.1 : ℕ) < j then q.1.2 s else
              q.2 s) : Finset (Tl k) × Run_St L k np n I C.F.N)) (μ.prod ρ) μ :=
          ((MeasurePreserving.id μM).prod (run_pi_mix (fun _ : T => run_r0 L np n)
            fun s => (s.1 : ℕ) < j)).comp (measurePreserving_prodAssoc μM ρ ρ)
        have h1 := run_indep hΘ (R := Set.univ) MeasurableSet.univ (fun _ _ => Iff.rfl) (hXm j)
          (Z := fun q => run_cb C.F j (run_H C q.1 q.2 u))
          ((run_cb_meas C.F j).comp hHm)
          (Ψ := fun q => run_nxt C.F j q.1 (run_rd C.F q.2 u))
          ((run_nxt_meas C.F j).comp (measurable_fst.prodMk
            ((run_rd_meas C.F u).comp measurable_snd))) (by
          rintro ⟨mk, z⟩ z'
          have a1 : run_past C.F j (run_H C mk (fun s : T => if (s.1 : ℕ) < j then z s else z' s)
              u) = run_past C.F j (run_H C mk z u) :=
            run_H_past hC mk j (fun s hs => ite_eq_left hs) u
          dsimp only
          rw [← run_nxt_past C.F hC.mono, a1]
          refine Prod.ext rfl (funext fun i => ?_)
          simp only [run_nxt, X]
          split_ifs with b1 b2
          · rfl
          · change run_rd C.F (fun s : T => if (s.1 : ℕ) < j then z s else z' s) u i = _
            have b3 := not_lt.2 (run_stg_ge hC.mono hj (not_lt.1 b1))
            exact run_rd_congr C.F fun y => congrArg Prod.fst (ite_eq_right b3)
          · rfl)
        rw [Measure.restrict_univ] at h1
        have h2 : (μ.map (X (j + 1))).map (run_cb C.F j) =
            μ.map fun q => run_cb C.F j (run_H C q.1 q.2 u) := by
          rw [Measure.map_map (run_cb_meas C.F j) (hXm (j + 1))]
          congr 1
          funext q
          exact run_cb_past C.F j _
        have h3 := run_rd_law (L := L) (np := np) C.F u
        rw [h2, h1, ← h3.map_eq]
        conv_rhs => rw [← Measure.map_id (μ := μ.map (X j))]
        have : IsProbabilityMeasure (μ.map (X j)) :=
          (Measure.isProbabilityMeasure_map_iff (hXm j).aemeasurable).2 inferInstance
        rw [Measure.map_prod_map _ _ measurable_id h3.measurable,
          Measure.map_map (run_nxt_meas C.F j) (measurable_id.prodMap h3.measurable)]
        rfl
      · have hev : Measurable fun p : Run_HS np n κ => p.1 j :=
          (measurable_pi_apply j).comp measurable_fst
        refine (ae_map_iff (hXm (j + 1)).aemeasurable (MeasurableSet.inter
          (((run_cb_meas C.F j).prodMk hev) (run_allowed_meas C.F hC.mono (run_cell C u) j))
          (measurableSet_eq_fun measurable_id (run_past_meas C.F (j + 1))))).2
            (ae_of_all _ fun q => ?_)
        have h1 := run_h_allowed hC hF q.1 (run_rd C.F q.2) (run_gG C.F q.2) (run_gD C.F q.2)
          (fun a i x hx => run_rd_emb hC q.2 a i x hx) u j hj
        have h2 : (X (j + 1) q).1 j = (run_H C q.1 q.2 u).1 j := by
          simp [X, run_past]
        refine ⟨?_, ?_⟩
        · change run_allowed C.F (run_cell C u) j (run_cb C.F j (X (j + 1) q)) ((X (j + 1) q).1 j)
          rw [h2, run_cb_past]
          exact (run_allowed_cb C.F hC.mono (run_cell C u) j (run_cb_cb C.F j _) _).2 h1
        · exact (run_past_past C.F (j + 1) _).symm
    obtain ⟨Good, h1, h2, h3⟩ := run_good hF (hW u) (hrun u) (fun j hj h => hgeo j hj _ h) hfam
    exact ⟨Good, h1, fun mk j hj => hback j (h2 j hj) mk, fun mk => hback (C.F.N + 1) h3 mk⟩
  choose Good h1 h2 h3 using key
  exact ⟨Good, h1, fun mk u => h2 u mk, fun mk u => h3 u mk⟩

end Anderson2D.Assign
