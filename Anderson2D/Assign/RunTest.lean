module

public import Anderson2D.Assign.RunRead
public import Anderson2D.Assign.Average

/-!
# The tests of one stage

The tests of one stage of the simultaneous assignment: the local tests of the primary squares and
the average tests of the auxiliary squares, §27.3, with the acceptance sets of the positions.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free

noncomputable section

namespace Anderson2D.Assign

variable {n : ℕ} {L k np : ℕ} [NeZero L] [NeZero np] [NeZero k] {κ I : Type} [Fintype I]

/-- The data of the tests: the table, the levels of the auxiliary squares, the exponent of the
rejection and the accepted histories of every square. -/
structure Run_Sys (L k np n : ℕ) [NeZero np] (κ I : Type) where
  /-- The table. -/
  C : Run_Cfg L k np n κ I
  /-- The levels. -/
  lev : I → ℕ
  /-- The exponent of the rejection. -/
  Hrej : ℝ
  /-- The accepted histories before the corrections. -/
  Good : Tl k ⊕ I → ℕ → Set (Run_HS np n κ)

/-- The conditions on the data of the tests. -/
structure Run_Sys.OK (Y : Run_Sys L k np n κ I) : Prop where
  /-- The table. -/
  C : Y.C.OK
  /-- The frame. -/
  F : ∃ cY, Y.C.F.OK cY
  /-- The accepted sets are measurable. -/
  good : ∀ u j, MeasurableSet (Y.Good u j)
  /-- The rejection of a position is at most one half. -/
  rej : 9 * Real.exp (-Y.Hrej / 2 ^ 19) ≤ 1 / 2

/-- The pasts of all squares. -/
abbrev Run_Pasts (k np n : ℕ) (κ I : Type) : Type := Tl k ⊕ I → Run_HS np n κ

/-- The law of the draws of a square. -/
abbrev run_gm (np n : ℕ) [NeZero np] : Measure (Fin n → Site np → ℝ) :=
  Measure.pi fun _ : Fin n => stdGauss (Site np)

/-- The last history of the square `u` is accepted. -/
def run_pg (Y : Run_Sys L k np n κ I) (u : Tl k ⊕ I) (j : ℕ) (θ : Run_Pasts k np n κ I) : Prop :=
  ∀ i, i + 1 = j → run_cb Y.C.F i (θ u) ∈ Y.Good u i

/-- The draws with which an auxiliary square is accepted. -/
def run_scs (Y : Run_Sys L k np n κ I) (j : ℕ) (q : I) (θ : Run_Pasts k np n κ I) :
    Set (Fin n → Site np → ℝ) :=
  {g | run_nxt Y.C.F j (θ (Sum.inr q)) g ∈ Y.Good (Sum.inr q) j}

/-- The success set of an auxiliary square, all draws when the success has mass below `1/2`. -/
def run_sx (Y : Run_Sys L k np n κ I) (j : ℕ) (q : I) (θ : Run_Pasts k np n κ I) :
    Set (Fin n → Site np → ℝ) :=
  {g | ENNReal.ofReal (1 / 2) ≤ run_gm np n (run_scs Y j q θ) → g ∈ run_scs Y j q θ}

/-- The law of the endpoint of an auxiliary square on its success set. -/
def run_sg (Y : Run_Sys L k np n κ I) (j : ℕ) (q : I) (θ : Run_Pasts k np n κ I) :
    Measure (Site np → ℝ) :=
  ((run_gm np n).restrict (run_sx Y j q θ)).map (Y.C.F.stEnd j)

/-- The cost of an auxiliary square over the earlier stages. -/
def run_Fv (Y : Run_Sys L k np n κ I) (j : ℕ) (θ : Run_Pasts k np n κ I) (q : I) : ℝ :=
  ∑ j' ∈ Finset.range j, ∑ y, (Y.C.F.stEnd j' (θ (Sum.inl (Y.C.la q))).2 y -
    Y.C.F.stEnd j' (θ (Sum.inr q)).2 y) ^ 2

/-- The constant `C₂` of the average test. -/
def run_C2 (H : ℝ) : ℝ := 2 * Host.costConst (1 / 2) * Real.exp H

/-- The local test of the primary square `a` fails. -/
def run_lbad (Y : Run_Sys L k np n κ I) (j : ℕ) (a : Tl k) (θ : Run_Pasts k np n κ I)
    (g : Fin n → Site np → ℝ) : Prop :=
  run_pg Y (Sum.inl a) j θ ∧ run_nxt Y.C.F j (θ (Sum.inl a)) g ∉ Y.Good (Sum.inl a) j

/-- The average test of the auxiliary squares of `a` fails. -/
def run_abad (Y : Run_Sys L k np n κ I) (j : ℕ) (a : Tl k) (θ : Run_Pasts k np n κ I)
    (g : Fin n → Site np → ℝ) : Prop := by
  classical exact
    (run_C2 Y.Hrej * psi (fun q : {q // Y.C.la q = a} => Y.lev q) (fun q => run_Fv Y j θ q) <
      psi (fun q : {q // Y.C.la q = a} => Y.lev q) fun q => run_Fv Y j θ q +
        Host.cost (run_sg Y j q θ) (Y.C.F.stEnd j g))

/-- One of the two tests of the square `a` fails at the stage `j`. -/
def run_bad (Y : Run_Sys L k np n κ I) (j : ℕ) (a : Tl k) (θ : Run_Pasts k np n κ I) :
    Set (Run_St L k np n I Y.C.F.N) :=
  {z | run_lbad Y j a θ (run_rd Y.C.F z (Sum.inl a)) ∨
    run_abad Y j a θ (run_rd Y.C.F z (Sum.inl a))}

/-! ### Measurability and mass -/

omit [NeZero L] [NeZero k] [Fintype I] in
/-- The rejection exponent is positive. -/
theorem Run_Sys.OK.pos [NeZero L] {Y : Run_Sys L k np n κ I} (hY : Y.OK) : 0 < Y.Hrej := by
  by_contra h
  have h1 : 1 ≤ Real.exp (-Y.Hrej / 2 ^ 19) :=
    Real.one_le_exp (div_nonneg (neg_nonneg.2 (not_lt.1 h)) (by positivity))
  linarith [hY.rej]

omit [Fintype I] [NeZero L] [NeZero k] in
/-- The success sets are measurable in the pasts. -/
theorem run_sx_meas [NeZero L] {Y : Run_Sys L k np n κ I} (hY : Y.OK) (j : ℕ) (q : I) :
    MeasurableSet {p : Run_Pasts k np n κ I × (Fin n → Site np → ℝ) | p.2 ∈ run_sx Y j q p.1} ∧
      ∀ θ, ENNReal.ofReal (1 / 2) ≤ run_gm np n (run_sx Y j q θ) := by
  have := run_std_prob (Site np)
  have h1 : MeasurableSet {p : Run_Pasts k np n κ I × (Fin n → Site np → ℝ) |
      p.2 ∈ run_scs Y j q p.1} := by
    have h2 : Measurable fun p : Run_Pasts k np n κ I × (Fin n → Site np → ℝ) =>
        run_nxt Y.C.F j (p.1 (Sum.inr q)) p.2 := by
      have h3 : Measurable fun p : Run_Pasts k np n κ I × (Fin n → Site np → ℝ) =>
          (p.1 (Sum.inr q), p.2) :=
        ((measurable_pi_apply (Sum.inr q)).comp measurable_fst).prodMk measurable_snd
      exact (run_nxt_meas Y.C.F j).comp h3
    exact h2 (hY.good _ j)
  have h2 : Measurable fun θ : Run_Pasts k np n κ I => run_gm np n (run_scs Y j q θ) :=
    measurable_measure_prodMk_left h1
  constructor
  · have h3 : MeasurableSet {p : Run_Pasts k np n κ I × (Fin n → Site np → ℝ) |
        ENNReal.ofReal (1 / 2) ≤ run_gm np n (run_scs Y j q p.1)} :=
      measurableSet_le measurable_const (h2.comp measurable_fst)
    have h4 : {p : Run_Pasts k np n κ I × (Fin n → Site np → ℝ) | p.2 ∈ run_sx Y j q p.1} =
        {p | ENNReal.ofReal (1 / 2) ≤ run_gm np n (run_scs Y j q p.1)}ᶜ ∪
          {p | p.2 ∈ run_scs Y j q p.1} := by
      ext p
      simp only [run_sx, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
      exact imp_iff_not_or
    rw [h4]
    exact h3.compl.union h1
  · intro θ
    by_cases h : ENNReal.ofReal (1 / 2) ≤ run_gm np n (run_scs Y j q θ)
    · refine h.trans (measure_mono fun g hg => ?_)
      exact fun _ => hg
    · have h3 : run_sx Y j q θ = Set.univ := Set.eq_univ_of_forall fun g h' => absurd h' h
      rw [h3, measure_univ]
      exact ENNReal.ofReal_le_one.2 (by norm_num)

omit [Fintype I] in
/-- The laws of the endpoints on the success sets are dominated by the standard law and have mass
at least one half. -/
theorem run_sg_mass {Y : Run_Sys L k np n κ I} (hY : Y.OK) {j : ℕ} (hj : j ≤ Y.C.F.N) (q : I)
    (θ : Run_Pasts k np n κ I) : run_sg Y j q θ ≤ stdGauss (Site np) ∧
      ENNReal.ofReal (1 / 2) ≤ run_sg Y j q θ Set.univ := by
  obtain ⟨cY, hF⟩ := hY.F
  have hp : 0 < Y.C.F.𝔪 := lt_of_lt_of_le one_pos hF.1
  have h1 := run_stEnd_law (ι := Site np) Y.C.F (run_var_pos hF hj) hp
  constructor
  · rw [← h1.map_eq]
    exact Measure.map_mono Measure.restrict_le_self h1.measurable
  · unfold run_sg
    rw [Measure.map_apply h1.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact (run_sx_meas hY j q).2 θ

omit [Fintype I] [NeZero L] [NeZero k] in
/-- The costs of the earlier stages are measurable. -/
private theorem run_Fv_meas (Y : Run_Sys L k np n κ I) (j : ℕ) (q : I) :
    Measurable fun θ : Run_Pasts k np n κ I => run_Fv Y j θ q := by
  have h : ∀ (j' : ℕ) (u : Tl k ⊕ I) (y : Site np),
      Measurable fun θ : Run_Pasts k np n κ I => Y.C.F.stEnd j' (θ u).2 y := fun j' u y =>
    (measurable_pi_apply y).comp ((run_stEnd_meas Y.C.F j').comp
      (measurable_snd.comp (measurable_pi_apply u)))
  exact Finset.measurable_sum _ fun j' _ => Finset.measurable_sum _ fun y _ =>
    ((h j' _ y).sub (h j' _ y)).pow_const 2

omit [NeZero L] [NeZero k] in
/-- The average `Ψ` is measurable in the costs. -/
private theorem run_psi_meas {J : Type} [Fintype J] (lev : J → ℕ) :
    Measurable fun Fv : J → ℝ => psi lev Fv := by
  unfold psi
  exact Finset.measurable_sum _ fun r _ => (Finset.measurable_sum _ fun i _ =>
    Real.measurable_exp.comp ((measurable_pi_apply i).div_const 8)).const_mul _

/-- The failure of a test is measurable in the pasts and the state. -/
theorem run_bad_meas {Y : Run_Sys L k np n κ I} (hY : Y.OK) (j : ℕ) (a : Tl k) :
    MeasurableSet {p : Run_Pasts k np n κ I × Run_St L k np n I Y.C.F.N |
      p.2 ∈ run_bad Y j a p.1} := by
  classical
  have := run_std_prob (Site np)
  have hg : Measurable fun p : Run_Pasts k np n κ I × Run_St L k np n I Y.C.F.N =>
      run_rd Y.C.F p.2 (Sum.inl a) := (run_rd_meas Y.C.F (Sum.inl a)).comp measurable_snd
  have hθ : ∀ u, Measurable fun p : Run_Pasts k np n κ I × Run_St L k np n I Y.C.F.N => p.1 u :=
    fun u => (measurable_pi_apply u).comp measurable_fst
  simp only [run_bad, run_lbad, Set.mem_ofPred_eq]
  rw [Set.ofPred_or, Set.ofPred_and]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) ?_
  · have h : {p : Run_Pasts k np n κ I × Run_St L k np n I Y.C.F.N |
        run_pg Y (Sum.inl a) j p.1} = ⋂ (i : ℕ) (_ : i + 1 = j),
          {p | run_cb Y.C.F i (p.1 (Sum.inl a)) ∈ Y.Good (Sum.inl a) i} := by
      ext p
      simp only [run_pg, Set.mem_ofPred_eq, Set.mem_iInter]
    exact h ▸ MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      ((run_cb_meas Y.C.F i).comp (hθ _)) (hY.good _ i)
  · have h : Measurable fun p : Run_Pasts k np n κ I × Run_St L k np n I Y.C.F.N =>
        run_nxt Y.C.F j (p.1 (Sum.inl a)) (run_rd Y.C.F p.2 (Sum.inl a)) :=
      (run_nxt_meas Y.C.F j).comp ((hθ (Sum.inl a)).prodMk hg)
    exact h (hY.good _ j).compl
  · have h1 : ∀ q : {q // Y.C.la q = a}, Measurable fun p : Run_Pasts k np n κ I ×
        Run_St L k np n I Y.C.F.N => run_Fv Y j p.1 q := fun q =>
      (run_Fv_meas Y j q).comp measurable_fst
    have h2 : ∀ q : {q // Y.C.la q = a}, Measurable fun p : Run_Pasts k np n κ I ×
        Run_St L k np n I Y.C.F.N => Host.cost (run_sg Y j q p.1)
          (Y.C.F.stEnd j (run_rd Y.C.F p.2 (Sum.inl a))) := by
      intro q
      have h3 := run_cost_meas (run_gm np n) _ (run_sx_meas hY j q.val).1 (Y.C.F.stEnd j)
        (run_stEnd_meas Y.C.F j)
      have h4 : Measurable fun p : Run_Pasts k np n κ I × Run_St L k np n I Y.C.F.N =>
          (p.1, Y.C.F.stEnd j (run_rd Y.C.F p.2 (Sum.inl a))) :=
        measurable_fst.prodMk ((run_stEnd_meas Y.C.F j).comp hg)
      have h5 := h3.comp h4
      unfold Host.cost
      exact (h5.const_add 1).pow_const 2
    exact measurableSet_lt (((run_psi_meas _).comp (Measurable.of_eval h1)).const_mul _)
      ((run_psi_meas _).comp (Measurable.of_eval fun q => (h1 q).add (h2 q)))

/-- At the start of a stage the tests of a square fail with probability at most `e^{−H_rej}`. -/
theorem run_bad_le {Y : Run_Sys L k np n κ I} (hY : Y.OK) {j : ℕ} (hj : j ≤ Y.C.F.N) (a : Tl k)
    (θ : Run_Pasts k np n κ I)
    (h : run_pg Y (Sum.inl a) j θ → run_gm np n {g | run_nxt Y.C.F j (θ (Sum.inl a)) g ∉
      Y.Good (Sum.inl a) j} ≤ ENNReal.ofReal (Real.exp (-Y.Hrej) / 2)) :
    run_ref L k np n I Y.C.F.N (run_bad Y j a θ) ≤ ENNReal.ofReal (Real.exp (-Y.Hrej)) := by
  classical
  obtain ⟨cY, hF⟩ := hY.F
  have := run_std_prob (Site np)
  have hp : 0 < Y.C.F.𝔪 := lt_of_lt_of_le one_pos hF.1
  have hr := run_rd_law (L := L) (np := np) (k := k) (I := I) Y.C.F (Sum.inl a)
  have he := run_stEnd_law (ι := Site np) Y.C.F (run_var_pos hF hj) hp
  have h1 : run_ref L k np n I Y.C.F.N {z | run_lbad Y j a θ (run_rd Y.C.F z (Sum.inl a))} ≤
      ENNReal.ofReal (Real.exp (-Y.Hrej) / 2) := by
    by_cases hpg : run_pg Y (Sum.inl a) j θ
    · have h2 : Measurable fun g : Fin n → Site np → ℝ => run_nxt Y.C.F j (θ (Sum.inl a)) g :=
        (run_nxt_meas Y.C.F j).comp measurable_prodMk_left
      have h3 := hr.measure_preimage (s := {g | run_nxt Y.C.F j (θ (Sum.inl a)) g ∉
        Y.Good (Sum.inl a) j}) (h2 (hY.good (Sum.inl a) j).compl).nullMeasurableSet
      refine le_trans (measure_mono fun z hz => ?_) (h3.trans_le (h hpg))
      exact hz.2
    · have h2 : {z : Run_St L k np n I Y.C.F.N |
          run_lbad Y j a θ (run_rd Y.C.F z (Sum.inl a))} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => hpg hz.1
      rw [h2, measure_empty]
      exact zero_le
  have h2 : run_ref L k np n I Y.C.F.N {z | run_abad Y j a θ (run_rd Y.C.F z (Sum.inl a))} ≤
      ENNReal.ofReal (Real.exp (-Y.Hrej) / 2) := by
    rcases isEmpty_or_nonempty {q // Y.C.la q = a} with hE | hE
    · have h3 : {z : Run_St L k np n I Y.C.F.N |
          run_abad Y j a θ (run_rd Y.C.F z (Sum.inl a))} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun z hz => ?_
        change run_C2 Y.Hrej * psi _ _ < psi _ _ at hz
        simp [psi] at hz
      rw [h3, measure_empty]
      exact zero_le
    · have hC0 : 0 < Host.costConst (1 / 2) := by unfold Host.costConst; positivity
      have hC2 : 0 < run_C2 Y.Hrej := by unfold run_C2; positivity
      have h3 := average_markov (ι := Site np) (fun q : {q // Y.C.la q = a} => Y.lev q)
        (fun q => run_Fv Y j θ q) (fun q => run_sg Y j q θ) (fun q => (run_sg_mass hY hj q θ).1)
        (fun q => (run_sg_mass hY hj q θ).2) (run_C2 Y.Hrej) hC2
      have h4 : Host.costConst (1 / 2) / run_C2 Y.Hrej = Real.exp (-Y.Hrej) / 2 := by
        unfold run_C2
        rw [Real.exp_neg]
        field_simp
      rw [h4] at h3
      have h5 := (he.comp hr).measure_preimage (s := {x | run_C2 Y.Hrej *
        psi (fun q : {q // Y.C.la q = a} => Y.lev q) (fun q => run_Fv Y j θ q) <
          psi (fun q : {q // Y.C.la q = a} => Y.lev q) fun q => run_Fv Y j θ q +
            Host.cost (run_sg Y j q θ) x}) (by
        have a1 : ∀ q : {q // Y.C.la q = a}, Measurable fun x : Site np → ℝ =>
            Host.cost (run_sg Y j q θ) x := by
          intro q
          have b1 := (run_cost_meas (run_gm np n) _ (run_sx_meas hY j q.val).1 (Y.C.F.stEnd j)
            (run_stEnd_meas Y.C.F j)).comp (measurable_prodMk_left (x := θ))
          unfold Host.cost
          exact (b1.const_add 1).pow_const 2
        exact (measurableSet_lt measurable_const ((run_psi_meas _).comp
          (Measurable.of_eval fun q => (a1 q).const_add _))).nullMeasurableSet)
      refine (le_of_eq h5).trans ?_
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal h3
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Anderson2D.Assign
