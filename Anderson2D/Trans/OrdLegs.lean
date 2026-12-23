module

public import Anderson2D.Inner.LegExit
public import Anderson2D.Inner.RunLeg
public import Anderson2D.Trans.OrdFailMeas
public import Anderson2D.Unif.UnifEstimates

/-!
# The legs of a run stay in the margin guard: facts at the nodes

The alive flags, the band (9.2), (6.1), the node comparisons of §6.1.3 and the measurability of the
events at the nodes of the legs of §10.3.2 [sc-B22-2], as used on the ordinary legs of §34.
-/

@[expose] public section

noncomputable section

section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Return Anderson2D.Unif
open Anderson2D.Lists Anderson2D.Sharp Anderson2D.TwoGauss Anderson2D.Forest
open Anderson2D.Probe Anderson2D.Resp Anderson2D.Growth Anderson2D.RLists Anderson2D.Free
open Anderson2D.Native Anderson2D.Inner
open scoped Matrix.Norms.L2Operator

namespace Anderson2D.Trans

/-! ### The leg in force, the alive flags and the stop at a node -/

section Tools

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The run-level hypotheses are monotone in the threshold `N₀`. -/
theorem ordLegs_runHyps_mono {r : Run l n Ωs} {gp : GuardPar} {aH Ng N0 N0' AF D : ℝ}
    (h : RunHyps r gp aH Ng N0 AF D) (hN : N0' ≤ N0) : RunHyps r gp aH Ng N0' AF D := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5⟩, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨s1, s2, s3, hN.trans s4, s5⟩, h6, h7⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Alive through leg `i` up to `j` gives alive through leg `i` up to every `j' ≤ j`. -/
theorem ordLegs_aliveTo_mono (R : LegRun l n Ωs) {ω : GridSpace (Site l) n Ωs}
    {i j j' : ℕ} (h : R.AliveTo ω i j) (hj : j' ≤ j) : R.AliveTo ω i j' := by
  intro i' hi' j'' h1 h2
  refine h i' hi' j'' h1 (h2.trans ?_)
  split_ifs
  · exact le_rfl
  · exact min_le_min_left _ hj

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at a node `k ≥ ret 0` starts at or before `k`. -/
theorem ordLegs_ret_legIdx (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) : R.ret (R.legIdx k) ≤ k := by
  refine (hret.monotone (min_le_left (returns_idx R.ret k) R.J)).trans ?_
  rcases Nat.eq_zero_or_pos (returns_idx R.ret k) with hz | hpos
  · rw [hz]
    exact h0
  · obtain ⟨i, hi⟩ : ∃ i, returns_idx R.ret k = i + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hnot : i ∉ {i | k < R.ret (i + 1)} :=
      Nat.notMem_of_lt_sInf (by unfold returns_idx at hi; omega)
    rw [hi]
    simpa only [Set.mem_ofPred_eq, not_lt] using hnot

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force is at most `J`, and before the end node of the last leg it ends after `k`. -/
theorem ordLegs_legIdx_spec (R : LegRun l n Ωs) (hret : StrictMono R.ret) {k : ℕ}
    (h0 : R.ret 0 ≤ k) (hJ : k < R.ret (R.J + 1)) :
    R.legIdx k ≤ R.J ∧ R.ret (R.legIdx k) ≤ k ∧ k < R.ret (R.legIdx k + 1) := by
  have hle : returns_idx R.ret k ≤ R.J := Nat.sInf_le hJ
  have he : R.legIdx k = returns_idx R.ret k := min_eq_left hle
  refine ⟨min_le_right _ _, ordLegs_ret_legIdx R hret h0, ?_⟩
  rw [he]
  exact Nat.sInf_mem (s := {i | k < R.ret (i + 1)}) ⟨R.J, hJ⟩

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- Before the first return the leg in force is leg `0`. -/
theorem ordLegs_legIdx_zero (R : LegRun l n Ωs) {k : ℕ} (hk : k < R.ret 1) :
    R.legIdx k = 0 := by
  unfold LegRun.legIdx
  have : returns_idx R.ret k = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (show k < R.ret (0 + 1) by rwa [zero_add]))
  rw [this]
  exact Nat.zero_min _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The leg in force at a node of `[ret p, ret (p + 1))`, `p ≤ J`, is `p`. -/
theorem ordLegs_legIdx_eq (R : LegRun l n Ωs) (hret : StrictMono R.ret) {p k : ℕ}
    (hpJ : p ≤ R.J) (h1 : R.ret p ≤ k) (h2 : k < R.ret (p + 1)) : R.legIdx k = p := by
  unfold LegRun.legIdx
  rw [uniform_returnsIdx_eq hret h1 h2]
  exact min_eq_left hpJ

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The track stopped at the incoming trace of node `k` has the data of the track below `k`. -/
theorem ordLegs_stop_dat (T : Spatial.Track l) {k j : ℕ} (h : j ≠ k) :
    (trackStopAt T k).dat j = T.dat j := by
  unfold trackStopAt
  exact Function.update_of_ne h _ _

/-- The track stopped at a node of a consistent track is consistent. -/
theorem ordLegs_stop_consistent {T : Spatial.Track l} (h : T.Consistent) (k : ℕ) :
    (trackStopAt T k).Consistent := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    change T.pre j = Function.update T.dat j (T.pre j) j
    exact (Function.update_self (f := T.dat) j (T.pre j)).symm
  · rw [ordLegs_stop_dat T hjk]
    exact h j hj

/-- The basic data of §6.1.3 up to node `k + 1` give them up to node `k` when the scale is
monotone along the nodes. -/
theorem ordLegs_basic_pred (T : Spatial.Track l) {m κm κp mlo mhi bin Bin J0 J60 : ℝ}
    {k : ℕ} (hm : 0 ≤ m) (hs : T.s k ≤ T.s (k + 1))
    (h : T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 (k + 1)) :
    T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun j hj => h1 j (by omega), fun j hj => h2 j (by omega), h3, le_trans ?_ h4, h5, h6⟩
  unfold Spatial.ellAt
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hm

/-- (6.1) up to node `k + 1` gives (6.1) up to node `k`. -/
theorem ordLegs_drift_pred (T : Spatial.Track l) {η : ℝ} {k : ℕ}
    (h : T.MassDrift η (k + 1)) : T.MassDrift η k :=
  fun v u hvu hu hr a => h v u hvu (by omega) hr a

/-- The returns (6.2) up to node `k + 1` with nonnegative errors give them up to node `k`. -/
theorem ordLegs_returns_pred (T : Spatial.Track l) {m κm κp d₀ Λ : ℝ} {lam : ℕ → ℝ}
    {k : ℕ} (hlam : ∀ j, 0 ≤ lam j) (h : T.Returns m κm κp d₀ Λ lam (k + 1)) :
    T.Returns m κm κp d₀ Λ lam k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj hj0 hjk => h1 j hj hj0 (by omega), h2, le_trans ?_ h3⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hlam j
  simp only [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, hj.2.1, by omega⟩

omit [NeZero l] in
/-- A grid comparable at `(1/2, 2)` is comparable at `(κ₋, κ₊)` for `κ₋ ≤ 1/2 ≤ 2 ≤ κ₊`. -/
theorem ordLegs_comparable_mono (G : Spatial.CellGrid l) {κm κp ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h1 : κm ≤ 1 / 2) (h2 : 2 ≤ κp) (hG : G.Comparable (1 / 2) 2 ℓ) :
    G.Comparable κm κp ℓ := by
  have key : ∀ {k : ℕ} (cz : ZMod l → Fin k), Spatial.ArcComparable cz (1 / 2) 2 ℓ →
      Spatial.ArcComparable cz κm κp ℓ := fun cz h i => by
    obtain ⟨a, len, h0, hl, hm, hlo, hhi⟩ := h i
    refine ⟨a, len, h0, hl, hm, ?_, ?_⟩
    · rcases hlo with h | h
      · exact Or.inl (le_trans (mul_le_mul_of_nonneg_right h1 hℓ) h)
      · exact Or.inr h
    · exact hhi.trans (mul_le_mul_of_nonneg_right h2 hℓ)
  exact ⟨key _ hG.1, key _ hG.2⟩

/-- The cell grids on the side-`L` torus form a countable type. -/
theorem ordLegs_cellGrid_countable : Countable (Spatial.CellGrid l) := by
  refine Function.Injective.countable (f := fun G : Spatial.CellGrid l =>
    ((⟨G.k₁, G.cx⟩ : Σ k : ℕ, ZMod l → Fin k), (⟨G.k₂, G.cy⟩ : Σ k : ℕ, ZMod l → Fin k))) ?_
  rintro ⟨k₁, k₂, cx, cy⟩ ⟨k₁', k₂', cx', cy'⟩ h
  simp only [Prod.mk.injEq, Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h1⟩, ⟨rfl, h2⟩⟩ := h
  rw [eq_of_heq h1, eq_of_heq h2]

end Tools

/-! ### The comparisons with the entrance at a node are adapted -/

section CompMeas

variable {l : ℕ} [NeZero l] {Ω : Type*} [MeasurableSpace Ω]

/-- The cell form (9.1) of a grid is continuous in the test vector. -/
theorem ordLegs_form_cont (G : Spatial.CellGrid l) (c : Site l → ℝ) :
    Continuous fun f => G.form c f := by
  have hmean : ∀ I, Continuous fun f : Site l → ℝ => G.cellMean c f I := fun I => by
    unfold Spatial.CellGrid.cellMean
    refine Continuous.div_const (continuous_finsetSum _ fun a _ => ?_) _
    by_cases h : G.cell a = I
    · simp only [h, ite_true]
      fun_prop
    · simp only [h, ite_false]
      exact continuous_const
  unfold Spatial.CellGrid.form
  refine (continuous_finsetSum _ fun a _ => ?_).add
    (continuous_finsetSum _ fun I _ => continuous_finsetSum _ fun I' _ => ?_)
  · exact continuous_const.mul (((continuous_apply a).sub (hmean _)).pow 2)
  · by_cases h : G.Adj I I'
    · simp only [h, ite_true]
      exact ((hmean I).sub (hmean I')).pow 2
    · simp only [h, ite_false]
      exact continuous_const

/-- The cell masses of a grid are measurable in measurable masses. -/
theorem ordLegs_cellMass_meas (G : Spatial.CellGrid l) {c : Ω → Site l → ℝ}
    (hc : Measurable c) (I : Fin G.k₁ × Fin G.k₂) : Measurable fun ω => G.cellMass (c ω) I := by
  unfold Spatial.CellGrid.cellMass
  refine Finset.measurable_sum _ fun a _ => ?_
  by_cases h : G.cell a = I
  · simp only [h, ite_true]
    exact (measurable_pi_apply a).comp hc
  · simp only [h, ite_false]
    exact measurable_const

/-- The cell form (9.1) of a grid is measurable in measurable masses. -/
theorem ordLegs_form_meas (G : Spatial.CellGrid l) {c : Ω → Site l → ℝ}
    (hc : Measurable c) (f : Site l → ℝ) : Measurable fun ω => G.form (c ω) f := by
  have hca : ∀ a, Measurable fun ω => c ω a := fun a => (measurable_pi_apply a).comp hc
  have hmean : ∀ I, Measurable fun ω => G.cellMean (c ω) f I := fun I => by
    unfold Spatial.CellGrid.cellMean
    refine Measurable.div (Finset.measurable_sum _ fun a _ => ?_) (ordLegs_cellMass_meas G hc I)
    by_cases h : G.cell a = I
    · simp only [h, ite_true]
      exact (hca a).mul_const _
    · simp only [h, ite_false]
      exact measurable_const
  unfold Spatial.CellGrid.form
  refine (Finset.measurable_sum _ fun a _ => ?_).add
    (Finset.measurable_sum _ fun I _ => Finset.measurable_sum _ fun I' _ => ?_)
  · exact (hca a).mul ((measurable_const.sub (hmean _)).pow_const 2)
  · by_cases h : G.Adj I I'
    · simp only [h, ite_true]
      exact ((hmean I).sub (hmean I')).pow_const 2
    · simp only [h, ite_false]
      exact measurable_const

/-- An event `p → Q(ω)` with a deterministic premise `p` is measurable when `Q` is under `p`. -/
theorem ordLegs_imp_meas {p : Prop} {Q : Ω → Prop} (h : p → MeasurableSet {ω | Q ω}) :
    MeasurableSet {ω | p → Q ω} := by
  by_cases hp : p
  · simpa only [hp, forall_const] using h hp
  · simp only [hp, IsEmpty.forall_iff, Set.ofPred_true, MeasurableSet.univ]

variable (m₀ β₀ : ℝ) {Gf : Ω → Matrix (Site l) (Site l) ℂ} {ν : Ω → Site l → ℂ}

/-- `D_ab` of (5.9) at a measurable family of states is measurable. -/
theorem ordLegs_D_meas (hG : Measurable Gf) (hν : Measurable ν) (a b : Site l) :
    Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).D a b := by
  have hC : Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).C a b :=
    (uniform_C_meas m₀ β₀ hG hν).eval_matrix
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).mass a := fun a =>
    (measurable_pi_apply a).comp hc
  unfold RespData.D
  exact (hC.norm.pow_const 2).div ((measurable_const.mul (hca a)).mul (hca b))

/-- The Laplacian `𝓛` at a measurable family of states is measurable entrywise. -/
theorem ordLegs_Lap_meas (hG : Measurable Gf) (hν : Measurable ν) (a b : Site l) :
    Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).Lap a b := by
  have hC : Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).C a b :=
    (uniform_C_meas m₀ β₀ hG hν).eval_matrix
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  unfold RespData.Lap RespData.T0
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    simp only [ite_true]
    exact ((measurable_pi_apply a).comp hc).sub ((hC.norm.pow_const 2).div_const _)
  · simp only [h, ite_false]
    exact measurable_const.sub ((hC.norm.pow_const 2).div_const _)

/-- `‖M‖_{L²(c)} ≤ t` for measurable masses and a measurable matrix is a measurable event. -/
theorem ordLegs_l2c_meas {c : Ω → Site l → ℝ} {M : Ω → Matrix (Site l) (Site l) ℂ}
    (hc : Measurable c) (hM : ∀ a b, Measurable fun ω => M ω a b) (t : ℝ) :
    MeasurableSet {ω | Anderson2D.Warm.L2cLe (c ω) (M ω) t} := by
  have hca : ∀ a, Measurable fun ω => c ω a := fun a => (measurable_pi_apply a).comp hc
  unfold Anderson2D.Warm.L2cLe
  refine uniform_meas_forall (X := Site l → ℂ) _ _ (fun f => ?_) (fun f => ?_) (fun ω => ?_)
    (fun ω => ?_)
  · refine Finset.measurable_sum _ fun a _ => (hca a).mul ?_
    simp only [Matrix.mulVec, dotProduct]
    exact (Finset.measurable_sum _ fun b _ => (hM a b).mul_const _).norm.pow_const 2
  · exact measurable_const.mul (Finset.measurable_sum _ fun a _ => (hca a).mul_const _)
  · refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    exact ((continuous_apply a).comp (continuous_const.matrix_mulVec continuous_id)).norm.pow 2
  · fun_prop

/-- The comparisons `LegComp` with the original entrance, on every grid `(1/2, 2)`-comparable at
the deterministic scale `ℓ`, at a measurable family of states, are a measurable event. -/
theorem ordLegs_legComp_meas (hG : Measurable Gf) (hν : Measurable ν)
    (ℓ κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ) :
    MeasurableSet {ω | ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 ℓ →
      LegComp (uniform_dat m₀ β₀ Gf ν ω) ℓ G κm κp mlo mhi b B Cε Rst W} := by
  classical
  have := ordLegs_cellGrid_countable (l := l)
  have hc := uniform_mass_meas m₀ β₀ (G := Gf) hν
  have hca : ∀ a, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).mass a := fun a =>
    (measurable_pi_apply a).comp hc
  have hP : ∀ a b, Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).P a b := fun a b =>
    (hca b).mul (ordLegs_D_meas m₀ β₀ hG hν a b)
  have hlap : ∀ f, Measurable fun ω => lapForm (uniform_dat m₀ β₀ Gf ν ω) f := fun f => by
    unfold lapForm
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun a _ => measurable_const.mul
      (Finset.measurable_sum _ fun b _ => (ordLegs_Lap_meas m₀ β₀ hG hν a b).mul_const _)
  have hlapc : ∀ ω, Continuous fun f => lapForm (uniform_dat m₀ β₀ Gf ν ω) f := fun ω => by
    unfold lapForm
    exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  -- the first clause: masses and form bounds on every comparable grid
  have h1 : MeasurableSet {ω | ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ →
      (∀ I, mlo ≤ G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ∧
        G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ≤ mhi) ∧
      FormBounds (uniform_dat m₀ β₀ Gf ν ω) G' b B} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun G' => ordLegs_imp_meas fun _ => ?_
    rw [Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun I => ?_).inter ?_
    · rw [Set.ofPred_and]
      exact (measurableSet_le measurable_const (ordLegs_cellMass_meas G' hc I)).inter
        (measurableSet_le (ordLegs_cellMass_meas G' hc I) measurable_const)
    · unfold FormBounds
      simp only [forall_and, Set.ofPred_and]
      exact (uniform_meas_forall _ _ (fun f => (ordLegs_form_meas G' hc f).const_mul b) hlap
        (fun ω => (ordLegs_form_cont G' _).const_mul b) hlapc).inter
        (uniform_meas_forall _ _ hlap (fun f => (ordLegs_form_meas G' hc f).const_mul B) hlapc
          (fun ω => (ordLegs_form_cont G' _).const_mul B))
  -- the compactness (9.7) at one accuracy
  have h2 : ∀ (G : Spatial.CellGrid l) (w : ℝ), MeasurableSet {ω |
      Compact (uniform_dat m₀ β₀ Gf ν ω) G (1 / 24) Cε w (Rst w)} := by
    intro G w
    unfold Compact
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · refine uniform_meas_forall _ _ (fun f => ?_) (fun f => ?_) (fun ω => ?_) (fun ω => ?_)
      · exact Finset.measurable_sum _ fun a _ => ((hca a).mul_const _).mul
          (Finset.measurable_sum _ fun b _ => (hP a b).mul_const _)
      · exact (measurable_const.mul (Finset.measurable_sum _ fun a _ => (hca a).mul_const _)).add
          (measurable_const.mul (Finset.measurable_sum _ fun I _ =>
            (Finset.measurable_sum _ fun a _ => (hca a).mul_const _).pow_const 2))
      · fun_prop
      · fun_prop
    · -- the cut at `ρ ≥ R` reads `R` only through the finite set of pairs it keeps
      set pat : ℝ → Finset (Site l × Site l) := fun R => Finset.univ.filter fun p =>
        R ≤ (torusDist p.1 p.2 : ℝ) * Real.sqrt (β₀ / m₀) with hpat
      have e : {ω | FarCut (uniform_dat m₀ β₀ Gf ν ω) w (Rst w)} =
          ⋂ (S : Finset (Site l × Site l)) (_ : ∃ R, Rst w ≤ R ∧ pat R = S),
            {ω | Anderson2D.Warm.L2cLe (uniform_dat m₀ β₀ Gf ν ω).mass (Matrix.of fun a b =>
              (((if (a, b) ∈ S then (uniform_dat m₀ β₀ Gf ν ω).P a b else 0 : ℝ)) : ℂ)) w} := by
        ext ω
        simp only [FarCut, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · rintro h S ⟨R, hR, rfl⟩
          have hR' := h R hR
          convert hR' using 4 with a b
          simp only [hpat, Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
        · intro h R hR
          have hR' := h (pat R) ⟨R, hR, rfl⟩
          convert hR' using 4 with a b
          simp only [hpat, Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
      rw [e]
      refine MeasurableSet.iInter fun S => MeasurableSet.iInter fun _ => ?_
      refine ordLegs_l2c_meas hc (fun a b => ?_) w
      simp only [Matrix.of_apply]
      by_cases h : (a, b) ∈ S
      · simp only [h, ite_true]
        exact Complex.measurable_ofReal.comp (hP a b)
      · simp only [h, ite_false]
        exact measurable_const
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun G => ordLegs_imp_meas fun _ => ?_
  unfold LegComp
  rw [Set.ofPred_and]
  refine h1.inter ?_
  simp only [Set.ofPred_forall]
  exact Finset.measurableSet_biInter _ fun w _ => h2 G w

end CompMeas

/-! ### The events of a run are adapted -/

section RunMeas

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The draw of step `k` at a site is measurable for the past at any node `K > k`. -/
theorem ordLegs_draw_meas (k K : ℕ) (hk : k < K) (y : Site l) :
    Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => drawAt ω k y := by
  by_cases hn : k < n
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k y) = fun ω => ω.2.1 ⟨k, hn⟩ y := by
      funext ω
      simp [drawAt, hn]
    rw [e]
    have h : Measurable[gridPast K] fun ω : GridSpace (Site l) n Ωs => ω.2.1 ⟨k, hn⟩ :=
      Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le ⟨k, hn⟩ hk le_rfl))
    exact (measurable_pi_apply y).comp h
  · have e : (fun ω : GridSpace (Site l) n Ωs => drawAt ω k y) = fun _ => 0 := by
      funext ω
      simp [drawAt, hn]
    rw [e]
    exact measurable_const

/-- The frozen potential of a run with a measurable base and start is adapted. -/
theorem ordLegs_state_adapted (r : Run l n Ωs) (hγ : 0 < r.γ) (hB : r.BaseOK)
    (hz : Measurable[gridPast r.k₀] r.z₀) (m : ℕ) :
    Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) := by
  classical
  have hθ : ∀ m, Measurable[gridPast (r.k₀ + m)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) := fun m =>
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hguard := fun k => stopRun_guard_measurable (l := l) r.E r.γ hγ r.gp.q r.gp.J r.gp.Ac
    r.gp.KV r.gp.K40 ((l : ℝ) ^ 2) 40 r.g k
  have hgd : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) →
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).2 ∈ r.guard ω (r.k₀ + m)} :=
    fun m hZ => ((hθ m).prodMk hZ) (hguard (r.k₀ + m))
  have key : ∀ m, Measurable[gridPast (r.k₀ + m)] (fun ω => (r.st ω m).2) ∧
      MeasurableSet[gridPast (r.k₀ + m)] {ω | (r.st ω m).1 = true} := by
    intro m
    induction m with
    | zero => exact ⟨hz, @MeasurableSet.const _ (gridPast (r.k₀ + 0)) (true = true)⟩
    | succ m ih =>
      have hle : gridPast (ι := Site l) (n := n) (Ωs := Ωs) (r.k₀ + m) ≤
          gridPast (r.k₀ + (m + 1)) := gridPast_mono (Nat.le_succ _)
      have hg := hgd m ih.1
      let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (r.k₀ + (m + 1))
      have hZ : Measurable (fun ω => (r.st ω m).2) := ih.1.mono hle le_rfl
      have hdraw : Measurable (fun ω : GridSpace (Site l) n Ωs => drawAt ω (r.k₀ + m)) :=
        Measurable.of_eval fun y =>
          ordLegs_draw_meas (n := n) (Ωs := Ωs) (r.k₀ + m) (r.k₀ + (m + 1)) (by omega) y
      have hbox : MeasurableSet
          {ω : GridSpace (Site l) n Ωs | ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun y =>
          measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply y).comp hdraw))
            measurable_const
      have hstep : MeasurableSet {ω | (r.st ω m).1 = true ∧
          (r.st ω m).2 ∈ r.guard ω (r.k₀ + m) ∧ ∀ y, |drawAt ω (r.k₀ + m) y| ≤ r.x} :=
        (hle _ ih.2).inter ((hle _ hg).inter hbox)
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
  exact (key m).1

/-- The resolvent of the state of a run at relative node `j` is measurable for the past at
`k₀ + j`. -/
theorem ordLegs_datG_meas (r : Run l n Ωs) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (h : RunHyps r gp aH Ng N0 AF D) (j : ℕ) :
    Measurable[gridPast (r.k₀ + j)] fun ω => (r.dat ω j).G := by
  have hγ : 0 < r.γ := h.2.2.2.2.1.1
  obtain ⟨-, -, hG⟩ := rootField_smooth' (l := l) r.E r.γ hγ
  have hB := h.2.1
  have hθ : Measurable[gridPast (r.k₀ + j)] fun ω =>
      (⟨r.H0 ω, hB.2 ω⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) :=
    (hB.1.mono (gridPast_mono (Nat.le_add_right _ _)) le_rfl).subtype_mk
  have hst := ordLegs_state_adapted r hγ hB h.2.2.1 j
  have hc := hG.comp (hθ.prodMk (hst.prodMk (measurable_const (a := r.t j))))
  exact hc

/-- The comparisons `LegComp` of leg `p` at its node `j`, on every grid `(1/2, 2)`-comparable
at a deterministic scale `ℓ`, are an event of the past at `ret p + j`. -/
theorem ordLegs_trk_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (p j : ℕ)
    (ℓ κm κp mlo mhi b B Cε : ℝ) (Rst : ℝ → ℝ) (W : Finset ℝ) :
    MeasurableSet[gridPast (R.ret p + j)] {ω | ∀ G : Spatial.CellGrid l,
      G.Comparable (1 / 2) 2 ℓ →
      LegComp ((R.leg p).dat ω j) ℓ G κm κp mlo mhi b B Cε Rst W} := by
  have hG := ordLegs_datG_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hν := uniform_datν_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  rw [hR.2.1 p] at hG hν
  exact @ordLegs_legComp_meas l _ _ (gridPast (R.ret p + j)) (1 / (R.leg p).γ)
    (remVar (R.leg p).γ ((R.leg p).t j)) (fun ω => ((R.leg p).dat ω j).G)
    (fun ω => ((R.leg p).dat ω j).ν) hG hν ℓ κm κp mlo mhi b B Cε Rst W

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The state of a run with `γ > 0` has `h = β/𝔪 > 0`. -/
theorem ordLegs_dat_h (r : Run l n Ωs) (hγ : 0 < r.γ) (ω : GridSpace (Site l) n Ωs)
    (j : ℕ) : 0 < (r.dat ω j).h := by
  change 0 < remVar r.γ (r.t j) / (1 / r.γ)
  unfold remVar
  positivity

/-- The time of node `j` of leg `i` is the grid time of the absolute node `ret i + j`. -/
theorem ordLegs_leg_t (R : LegRun l n Ωs) (hR : R.OK) (i j : ℕ) :
    (R.leg i).t j = gridTime (R.leg 0).g (R.ret i + j) := by
  unfold Run.t
  rw [(hR.2.2.1 i).2.2.2.1, hR.2.1 i]

/-- The operator bound of line 2 of (6.23) is monotone in its bound `0 ≤ s ≤ t`. -/
theorem ordLegs_opNormLe_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun a _ => by positivity))
  exact pow_le_pow_left₀ hs hst 2

end RunMeas

/-! ### Scalar rows of the constants chain -/

section Rows

/-- A power of a weight `0 < δ ≤ 1`, `δ ≤ 10^{−12}/(X + 1)`, times `0 ≤ Y ≤ X`, is at most
`10^{−12}`. -/
theorem ordLegs_row_pow {δ X Y : ℝ} {k : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδX : δ ≤ 1 / (10 ^ 12 * (X + 1))) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hk : 1 ≤ k) :
    δ ^ k * Y ≤ 1 / 10 ^ 12 := by
  have hX0 : 0 ≤ X := hY0.trans hYX
  have h1 := mul_le_mul_of_nonneg_right
    ((pow_le_of_le_one hδ.le hδ1 (show k ≠ 0 by omega)).trans hδX) hY0
  have h2 : 1 / (10 ^ 12 * (X + 1)) * Y ≤ 1 / 10 ^ 12 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- The `D_j` row of the low restarts: `2H₀° < H₀° + H₀⁺e^{−(s−i)/100}` and
`H_j⁺ ≥ max(D, 0)H₀⁺/H₀°` give `D ≤ H_j° + H_j⁺e^{−(s−i)/100}`. -/
theorem ordLegs_row_ceil {Dv Hc0 Hp0 Hcj Hpj i s : ℝ} (hHc0 : 0 < Hc0) (hHcj : 0 < Hcj)
    (hHpj : max Dv 0 * Hp0 / Hc0 ≤ Hpj) (hlt : 2 * Hc0 < ceilH Hc0 Hp0 i s) :
    Dv ≤ ceilH Hcj Hpj i s := by
  unfold ceilH at hlt ⊢
  have he0 : 0 < Real.exp (-(s - i) / 100) := Real.exp_pos _
  have hlt' : Hc0 < Hp0 * Real.exp (-(s - i) / 100) := by linarith
  have hD : max Dv 0 * Hp0 ≤ Hpj * Hc0 := by
    rw [div_le_iff₀ hHc0] at hHpj
    linarith
  have hY : max Dv 0 * Hc0 ≤ max Dv 0 * (Hp0 * Real.exp (-(s - i) / 100)) :=
    mul_le_mul_of_nonneg_left hlt'.le (le_max_right _ _)
  have hZ : max Dv 0 ≤ Hpj * Real.exp (-(s - i) / 100) := by
    by_contra hcon
    push Not at hcon
    have h1 := mul_lt_mul_of_pos_right hcon hHc0
    nlinarith [le_max_right Dv 0]
  linarith [le_max_left Dv 0]

/-- The scalar rows of leg `0` (§9.2.4 [sc-B19-12], §18.2 [re:uniform]): the leg starts at
`t_w` with `i_c = (2 + ε_i⁺)t_w + log 2K_f⁺` and `i_e = ε_i⁺t_w + log K_f⁺`; with
`C₁(1 + t_w) ≤ T₁`, `log K_f⁺ ≤ t_w` and `C₁` above the thresholds of the rows. -/
theorem ordLegs_rows_zero {tw T1 C1 Cinit ηsrc αret Cκ εp Kfp : ℝ} (htw : 0 ≤ tw)
    (hT1 : C1 * (1 + tw) ≤ T1) (hC1 : 1 ≤ C1) (hη : 0 < ηsrc) (hα : 0 < αret)
    (hC1e : (3 + 100 * Cinit) / ηsrc ≤ C1) (hC1κ : 400 * Cκ ≤ C1)
    (hC1f : 70 * (4 + εp + Real.log (2 * Kfp)) / αret ≤ C1) (hCinit : 2 * εp + 4 ≤ Cinit)
    (hKf : Real.log Kfp ≤ tw) (hεp : 0 ≤ εp) (hKfp : 1 ≤ Kfp) :
    (3 + 100 * Cinit) * tw + 1 ≤ ηsrc * T1 ∧ 400 * Cκ ≤ T1 ∧
      εp * tw + Real.log Kfp ≤ 100 * Cinit * tw ∧
      35 * (1 + ((2 + εp) * tw + Real.log (2 * Kfp))) ≤ αret * T1 / 2 := by
  have hCtw : C1 ≤ C1 * (1 + tw) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hL2 : 0 ≤ Real.log (2 * Kfp) := Real.log_nonneg (by linarith)
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have h1 : 3 + 100 * Cinit ≤ ηsrc * C1 := by rwa [div_le_iff₀' hη] at hC1e
    have h2 : ηsrc * (C1 * (1 + tw)) ≤ ηsrc * T1 := mul_le_mul_of_nonneg_left hT1 hη.le
    nlinarith
  · nlinarith
  · have h1 : 70 * (4 + εp + Real.log (2 * Kfp)) ≤ αret * C1 := by
      rwa [div_le_iff₀' hα] at hC1f
    have h2 : αret * (C1 * (1 + tw)) ≤ αret * T1 := mul_le_mul_of_nonneg_left hT1 hα.le
    nlinarith

/-- The scalar rows of a leg `p ≥ 1` (§18.2 [re:uniform]): the leg starts at `T_p` with
`i_c = (2 + 7τ)T_p + log 2` and `i_e = 7τT_p`; with `R_*T_p ≤ T_{p+1}`, `T_p ≥ 834` and `R_*`
above the thresholds of the rows. -/
theorem ordLegs_rows_succ {Tp Tq Rs Cinit ηsrc αret τ : ℝ} (hTp : 834 ≤ Tp)
    (hstep : Rs * Tp ≤ Tq) (hη : 0 < ηsrc) (hα : 0 < αret) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 40000)
    (hRsη : (4 + 100 * Cinit) / ηsrc ≤ Rs) (hRsα : 141 / αret ≤ Rs) (hCinit : 2 ≤ Cinit) :
    (3 + 100 * Cinit) * Tp + 1 ≤ ηsrc * Tq ∧ 7 * τ * Tp ≤ 100 * Cinit * Tp ∧
      35 * (1 + ((2 + 7 * τ) * Tp + Real.log 2)) ≤ αret * Tq / 2 := by
  have hTp0 : 0 ≤ Tp := by linarith
  refine ⟨?_, by nlinarith, ?_⟩
  · have h1 : 4 + 100 * Cinit ≤ ηsrc * Rs := by rwa [div_le_iff₀' hη] at hRsη
    have h2 : ηsrc * (Rs * Tp) ≤ ηsrc * Tq := mul_le_mul_of_nonneg_left hstep hη.le
    nlinarith
  · have h1 : 141 ≤ αret * Rs := by rwa [div_le_iff₀' hα] at hRsα
    have h2 : αret * (Rs * Tp) ≤ αret * Tq := mul_le_mul_of_nonneg_left hstep hα.le
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    nlinarith

/-- The return times of §18.2 grow: with `T₁ > 0` and `R_*T_i ≤ T_{i+1}`, `R_* ≥ 2`, for
`1 ≤ i < J`, one has `T₁ ≤ T_b` and `2T_a ≤ T_b` for `1 ≤ a < b ≤ J`. -/
theorem ordLegs_grow (T : ℕ → ℝ) (J : ℕ) (Rs : ℝ) (hRs : 2 ≤ Rs) (h1 : 0 < T 1)
    (hstep : ∀ i, 1 ≤ i → i < J → Rs * T i ≤ T (i + 1)) :
    (∀ b, 1 ≤ b → b ≤ J → T 1 ≤ T b) ∧ (∀ a b, 1 ≤ a → a + 1 ≤ b → b ≤ J → 2 * T a ≤ T b) := by
  have hA : ∀ b, 1 ≤ b → b ≤ J → T 1 ≤ T b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hb ih =>
      intro hbJ
      have h := hstep b hb (by omega)
      have h' := ih (by omega)
      have h0 : 0 ≤ T b := by linarith
      have := mul_le_mul_of_nonneg_right hRs h0
      linarith
  refine ⟨hA, fun a b ha hab hbJ => ?_⟩
  induction b, hab using Nat.le_induction with
  | base =>
    have h := hstep a ha (by omega)
    have h0 : 0 ≤ T a := by have := hA a ha (by omega); linarith
    have := mul_le_mul_of_nonneg_right hRs h0
    linarith
  | succ b hb ih =>
    have h := hstep b (by omega) (by omega)
    have h' := ih (by omega)
    have h0 : 0 ≤ T b := by have := hA b (by omega) (by omega); linarith
    have := mul_le_mul_of_nonneg_right hRs h0
    linarith

/-- The scalar rows of the step at a return of time `t` (§18.2 [re:uniform]), with `𝔪 = 1/γ`,
`log 𝔪 ≤ t_w`, `C₁(1 + t_w) ≤ t ≤ p/100`, `L ≥ 2` and `C₁ ≥ max(4000·max(c_K, 1), C_log,
4 log κ₊)`: `C_log log(e𝔪) ≤ t`, `κ₊ℓ_t ≤ e^t`, the charge inequality with `K = 𝔪^{max(c_K,1)}`,
and `ℓ_t ≤ L`, where `ℓ_t = 𝔪e^{t/2}`. -/
theorem ordLegs_retRows (l : ℕ) [NeZero l] (γ tw t C1 Clog κp cK τ αret : ℝ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (htw : Real.log (1 / γ) ≤ tw)
    (hC1 : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1) (ht : C1 * (1 + tw) ≤ t)
    (htp : t ≤ pVol l / 100) (hl : 2 ≤ (l : ℝ)) (hκp : 4 ≤ κp) (hτ : 0 < τ)
    (hτb : τ ≤ 1 / 40000) (hα : 0 < αret) (hατ : αret ≤ τ / 10 ^ 5) :
    Clog * Real.log (Real.exp 1 * (1 / γ)) ≤ t ∧ κp * Spatial.ellAt (1 / γ) t ≤ Real.exp t ∧
    Real.exp (-(1 / 200 * t)) * ((1 / γ) ^ max cK 1 + ((1 / γ) ^ max cK 1) ^ 2 *
          Real.exp (5 * τ * t)) ^ 2 *
        ((1 / γ) ^ max cK 1 * Real.exp (αret * t) + Real.exp (-(1 / 200 * t))) ≤ 1 ∧
    Spatial.ellAt (1 / γ) t ≤ l := by
  have ha : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have ha0 : 0 < 1 / γ := by positivity
  have hL0 : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ha
  have htw0 : 0 ≤ tw := hL0.trans htw
  have hc1 : (1 : ℝ) ≤ max cK 1 := le_max_right _ _
  have hCa : 4000 * max cK 1 ≤ C1 := (le_max_left _ _).trans hC1
  have hCb : Clog ≤ C1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hC1
  have hCc : 4 * Real.log κp ≤ C1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hC1
  have hC4000 : 4000 ≤ C1 := by linarith
  have hC0 : 0 ≤ C1 := by linarith
  have hexp : C1 * (1 + tw) = C1 + C1 * tw := by ring
  have hCtw : C1 * Real.log (1 / γ) ≤ C1 * tw := mul_le_mul_of_nonneg_left htw hC0
  have hCtw0 : 0 ≤ C1 * tw := mul_nonneg hC0 htw0
  have htC : C1 ≤ t := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hLt : C1 * Real.log (1 / γ) ≤ t := by linarith
  have hcLt : 4000 * max cK 1 * Real.log (1 / γ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right hCa hL0) hLt
  have hL4000 : 4000 * Real.log (1 / γ) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_right hC4000 hL0) hLt
  have hexpL : Real.exp (Real.log (1 / γ)) = 1 / γ := Real.exp_log ha0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.log_mul (Real.exp_pos 1).ne' ha0.ne', Real.log_exp]
    have h1 : Clog * (1 + Real.log (1 / γ)) ≤ C1 * (1 + Real.log (1 / γ)) :=
      mul_le_mul_of_nonneg_right hCb (by linarith)
    have h2 : C1 * (1 + Real.log (1 / γ)) ≤ C1 * (1 + tw) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · unfold Spatial.ellAt
    have hκ0 : (0 : ℝ) < κp := by linarith
    rw [← Real.exp_log hκ0, ← hexpL, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  · set K := (1 / γ) ^ max cK 1 with hK
    have hKe : K = Real.exp (max cK 1 * Real.log (1 / γ)) := by
      rw [hK, Real.rpow_def_of_pos ha0, mul_comm]
    have hK1 : 1 ≤ K := Real.one_le_rpow ha (by linarith)
    set e1 := Real.exp (-(1 / 200 * t)) with he1d
    set e5 := Real.exp (5 * τ * t) with he5d
    set eα := Real.exp (αret * t) with heαd
    have he1 : e1 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he5 : 1 ≤ e5 := Real.one_le_exp (by positivity)
    have heα : 1 ≤ eα := Real.one_le_exp (by positivity)
    have hK2 : K ≤ K ^ 2 * e5 := by
      have h1 : K * 1 ≤ K * K := mul_le_mul_of_nonneg_left hK1 (by linarith)
      have h2 : K * K * 1 ≤ K * K * e5 := mul_le_mul_of_nonneg_left he5 (by positivity)
      rw [sq]
      linarith
    have hA : K + K ^ 2 * e5 ≤ 2 * (K ^ 2 * e5) := by linarith
    have hKα : 1 ≤ K * eα := one_le_mul_of_one_le_of_one_le hK1 heα
    have hB : K * eα + e1 ≤ 2 * (K * eα) := by linarith
    have hs1 : e1 * (K + K ^ 2 * e5) ^ 2 * (K * eα + e1) ≤
        e1 * (2 * (K ^ 2 * e5)) ^ 2 * (2 * (K * eα)) := by
      have hK0 : 0 ≤ K := by linarith
      have hp1 : 0 ≤ K + K ^ 2 * e5 := by positivity
      have hp2 : 0 ≤ K * eα + e1 := by positivity
      gcongr
    have hpow : ∀ (k : ℕ) (x : ℝ), Real.exp ((k : ℝ) * x) = Real.exp x ^ k :=
      fun k x => Real.exp_natCast_mul k x
    have hid : e1 * (2 * (K ^ 2 * e5)) ^ 2 * (2 * (K * eα)) =
        8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
          ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, hpow, hpow, hKe]
      ring
    have hτt : τ * t ≤ 1 / 40000 * t := mul_le_mul_of_nonneg_right hτb ht0
    have hαt : αret * t ≤ 1 / 40000 * t :=
      mul_le_mul_of_nonneg_right (by linarith) ht0
    have hX : -(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
        ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t ≤ -3 := by
      push_cast
      linarith
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h := Real.exp_one_gt_d9
      have e : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← hpow]
        norm_num
      have h27 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [e]
      norm_num at h27
      linarith
    have hfin : 8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
        ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) ≤ 1 := by
      have h2 : Real.exp 3 * Real.exp (-3) = 1 := by rw [← Real.exp_add]; norm_num
      have h3 : 0 < Real.exp (-3) := Real.exp_pos _
      calc 8 * Real.exp (-(1 / 200 * t) + ((5 : ℕ) : ℝ) * (max cK 1 * Real.log (1 / γ)) +
            ((2 : ℕ) : ℝ) * (5 * τ * t) + αret * t) ≤ 8 * Real.exp (-3) := by
            gcongr
        _ ≤ Real.exp 3 * Real.exp (-3) := mul_le_mul_of_nonneg_right he3 h3.le
        _ = 1 := h2
    exact (hs1.trans_eq hid).trans hfin
  · unfold Spatial.ellAt
    have hl0 : (0 : ℝ) < l := by linarith
    rw [← hexpL, ← Real.exp_add, ← Real.exp_log hl0]
    apply Real.exp_le_exp.2
    have hp : pVol l = 1 + 2 * Real.log l := by
      unfold pVol
      rw [Real.log_pow]
      push_cast
      ring
    have hlog2 : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) hl
    have := Real.log_two_gt_d9
    rw [hp] at htp
    linarith

open scoped Classical in
/-- (6.2) at the return `ret (i + 1)` of the track of the legs (§10.3.2 [sc-B22-2], §18.2
[re:uniform]): from the step at a return, applied to the incoming trace when it has the common
event and (9.2) with error `1/4` at `ρ₁`, with error `C(2r_iγ)`. -/
theorem ordLegs_retStep (gp : GuardPar)
    (κm κp ρ₁ cK ym Cmp τ αret Hn An Clog Crs srs m₀rs C1 tw a0 : ℝ) (m' : ℕ) (S : ℕ → ℝ)
    (hStep :
      ∀ (l : ℕ) [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ T : ℝ) (Z : Site l → ℝ)
        (cg : Spatial.CellGrid l) (N r : ℕ) (Δ : ℕ → Matrix (Site l) (Site l) ℂ)
        (F : ℕ → Finset (Site l)) (acc : ℕ → Prop) (m : ℂ) (ρ₀ : ℝ),
        RealSym H0 → 0 < γ → γ ≤ 1 → m₀rs ≤ 1 / γ →
        Clog * Real.log (Real.exp 1 * (1 / γ)) ≤ T → T ≤ pVol l / 100 → pVol l ≤ 1 / γ →
        2 * (r : ℝ) * γ ≤ srs → 2 * (Crs * (2 * (r : ℝ) * γ)) ≤ 1 - gp.q →
        κp * Spatial.ellAt (1 / γ) T ≤ Real.exp T →
        Real.exp (-(1 / 200 * T)) * ((1 / γ) ^ max cK 1 + ((1 / γ) ^ max cK 1) ^ 2 *
            Real.exp (5 * τ * T)) ^ 2 *
          ((1 / γ) ^ max cK 1 * Real.exp (αret * T) + Real.exp (-(1 / 200 * T))) ≤ 1 →
        1 ≤ ρ₁ * Spatial.ellAt (1 / γ) T → Spatial.ellAt (1 / γ) T ≤ l →
        HopRange H0 ((1 / γ) ^ cK) →
        (∀ c < N, OrdComp (Δ c) (F c) r ((1 / γ) ^ cK)) →
        (∀ c c', c < N → c' < N → c ≠ c' → Separated (F c) (F c') T) →
        (∀ c < N, (acc c ↔ ∀ x, InverseTests (stateData' H0 E γ (Z, T)) (Δ c) (F c) x
          (Real.exp (5 * τ * T)) (Real.exp (-(2 * τ * T))))) →
        cg.Comparable κm κp (Spatial.ellAt (1 / γ) T) → ym ≤ m.im → ‖m‖ ≤ Cmp →
        UnifGood (stateData' H0 E γ (Z, T)) cg N Δ αret T gp.q Hn An (4 * m') (m' + 10) S m ρ₀
          (1 / 4) →
        EmpErr (stateData' H0 E γ (Z, T)) m ρ₁ (1 / 4) →
        (uniform_cycGrid cg κm κp (Spatial.ellAt (1 / γ) T)).ReturnHyp
            (Spatial.SpatialData.ofResp (stateData' H0 E γ (Z, T)))
            (Spatial.SpatialData.ofResp
              (stateData' (H0 + ∑ c ∈ (Finset.range N).filter acc, Δ c) E γ (Z, T)))
            (Crs * (2 * (r : ℝ) * γ)) ∧
          ∀ (x₀ y₀ : ZMod l) (Rr : ℕ), ρ₁ * ellOf (stateData' H0 E γ (Z, T)) ≤ Rr →
            Real.sqrt (∑ a ∈ sqrW x₀ y₀ Rr,
              ‖(stateData' (H0 + ∑ c ∈ (Finset.range N).filter acc, Δ c) E γ (Z, T)).ν a -
                (stateData' H0 E γ (Z, T)).ν a‖ ^ 2) ≤ Crs * (2 * (r : ℝ) * γ) * Rr)
    {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (R : LegRun l n Ωs) (hR : R.OK) (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ) (rk : ℕ → ℕ)
    (m : ℂ) (ρ₀ : ℝ) (ω : GridSpace (Site l) n Ωs) (i : ℕ) (hi : i < R.J)
    (hRS : RealSym ((R.leg i).H0 ω)) (hγ0 : 0 < (R.leg 0).γ) (hγ1 : (R.leg 0).γ ≤ 1)
    (hm₀ : m₀rs ≤ 1 / (R.leg 0).γ) (hvol1 : pVol l ≤ 1 / (R.leg 0).γ) (hl2 : (2 : ℝ) ≤ l)
    (hργ : 1 ≤ ρ₁ * (1 / (R.leg 0).γ)) (hlog : Real.log (1 / (R.leg 0).γ) ≤ tw)
    (hC1 : max (4000 * max cK 1) (max Clog (4 * Real.log κp)) ≤ C1) (hκp : 4 ≤ κp)
    (hτ : 0 < τ) (hτb : τ ≤ 1 / 40000) (hα : 0 < αret) (hατ : αret ≤ τ / 10 ^ 5)
    (hCrs : 0 < Crs) (hq1 : gp.q < 1) (ha0s : a0 ≤ srs / 2)
    (ha0q : a0 ≤ (1 - gp.q) / (4 * Crs)) (hymm : ym ≤ m.im) (hmC : ‖m‖ ≤ Cmp)
    (hT : ∀ i, T i = gridTime (R.leg 0).g (R.ret i)) (hTi : C1 * (1 + tw) ≤ T (i + 1))
    (hTiJ : T (i + 1) ≤ pVol l / 100) (ha0i : ((rk i : ℝ) + 1) * (R.leg 0).γ ≤ a0)
    (hHop : HopRange ((R.leg i).H0 ω) ((1 / (R.leg 0).γ) ^ cK))
    (hord : ∀ c, c < R.nc i →
      OrdComp (R.comp i c ω) (R.supp i c ω) (rk i) ((1 / (R.leg 0).γ) ^ cK))
    (hsep : ∀ c c', c < R.nc i → c' < R.nc i → c ≠ c' →
      Separated (R.supp i c ω) (R.supp i c' ω) (T (i + 1)))
    (hacc : ∀ c, c < R.nc i → (R.acc i c ω ↔ ∀ x, InverseTests (R.datAt ω i (R.ret (i + 1)))
      (R.comp i c ω) (R.supp i c ω) x (Real.exp (5 * τ * T (i + 1)))
        (Real.exp (-(2 * τ * T (i + 1))))))
    (hcg : (cg (i + 1)).Comparable κm κp (Spatial.ellAt (1 / (R.leg 0).γ) (T (i + 1))))
    (hUG : UnifGood (R.datAt ω i (R.ret (i + 1))) (cg (i + 1)) (R.nc i)
      (fun c => R.comp i c ω) αret (T (i + 1)) gp.q Hn An (4 * m') (m' + 10) S m ρ₀ (1 / 4))
    (hE : EmpErr (R.datAt ω i (R.ret (i + 1))) m ρ₁ (1 / 4)) :
    (uniform_legGrid R cg κm κp (R.ret (i + 1) - R.ret 0)).ReturnHyp
      ((R.legTrack (uniform_legGrid R cg κm κp) ω).pre (R.ret (i + 1) - R.ret 0))
      ((R.legTrack (uniform_legGrid R cg κm κp) ω).dat (R.ret (i + 1) - R.ret 0))
      (Crs * (2 * (rk i : ℝ) * (R.leg 0).γ)) := by
  obtain ⟨e1, -⟩ := uniform_datAt_ret R hR i ω
  rw [← hT (i + 1)] at e1
  rw [e1] at hUG hE
  obtain ⟨hrClog, hrκ, hrch, hrℓ⟩ := ordLegs_retRows l (R.leg 0).γ tw (T (i + 1)) C1 Clog κp cK
    τ αret hγ0 hγ1 hlog hC1 hTi hTiJ hl2 hκp hτ hτb hα hατ
  have hTi0 : 0 ≤ T (i + 1) := by
    have h1 : 1000 ≤ C1 := by
      have := le_max_right cK 1
      linarith [le_max_left (4000 * max cK 1) (max Clog (4 * Real.log κp))]
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 1 / (R.leg 0).γ by
      rw [le_div_iff₀ hγ0]; linarith)
    nlinarith
  have hρℓ : 1 ≤ ρ₁ * Spatial.ellAt (1 / (R.leg 0).γ) (T (i + 1)) := by
    unfold Spatial.ellAt
    have h1 : 1 ≤ Real.exp (T (i + 1) / 2) := Real.one_le_exp (by linarith)
    have h0 : 0 ≤ ρ₁ * (1 / (R.leg 0).γ) := by linarith
    calc (1 : ℝ) ≤ ρ₁ * (1 / (R.leg 0).γ) * 1 := by linarith
      _ ≤ ρ₁ * (1 / (R.leg 0).γ) * Real.exp (T (i + 1) / 2) := mul_le_mul_of_nonneg_left h1 h0
      _ = _ := by ring
  have hrγ : (rk i : ℝ) * (R.leg 0).γ ≤ a0 := by linarith
  have hrs : 2 * (rk i : ℝ) * (R.leg 0).γ ≤ srs := by linarith
  have hrq : 2 * (Crs * (2 * (rk i : ℝ) * (R.leg 0).γ)) ≤ 1 - gp.q := by
    have h2 : 4 * Crs * ((rk i : ℝ) * (R.leg 0).γ) ≤ 4 * Crs * ((1 - gp.q) / (4 * Crs)) :=
      mul_le_mul_of_nonneg_left (hrγ.trans ha0q) (by positivity)
    have h3 : 4 * Crs * ((1 - gp.q) / (4 * Crs)) = 1 - gp.q := by field_simp
    linarith
  have hst := hStep l ((R.leg i).H0 ω) (R.leg 0).E (R.leg 0).γ (T (i + 1))
    ((R.leg i).st ω (R.ret (i + 1) - R.ret i)).2 (cg (i + 1)) (R.nc i) (rk i)
    (fun c => R.comp i c ω) (fun c => R.supp i c ω) (fun c => R.acc i c ω) m ρ₀ hRS hγ0 hγ1
    hm₀ hrClog hTiJ hvol1 hrs hrq hrκ hrch hρℓ hrℓ hHop hord hsep
    (fun c hc => by rw [← e1]; exact hacc c hc) hcg hymm hmC hUG hE
  refine uniform_legTrack_ret R hR cg κm κp _ hi ω ?_
  rw [← hT (i + 1)]
  exact hst.1

/-- A coefficient `K ≥ 0` times `x ≤ g/(3(K + 1))`, `g ≥ 0`, is at most `g/3`. -/
theorem ordLegs_frac {K x g : ℝ} (hK : 0 ≤ K) (hg : 0 ≤ g)
    (hx : x ≤ g / (3 * (K + 1))) : K * x ≤ g / 3 := by
  refine (mul_le_mul_of_nonneg_left hx hK).trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

end Rows

/-! ### A node of the margin guard -/

section Node

variable {l : ℕ} [NeZero l]

/-- The masses of a state are nonnegative. -/
theorem ordLegs_mass_nonneg (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) (a : Site l) : 0 ≤ (stateData' H0 E γ p).mass a := by
  change 0 ≤ remVar γ _ / (1 / γ) * _ ^ 2
  unfold remVar
  positivity

/-- The node tests of a leg at the schedule of (9.18)–(9.19), after the start: `J₀ + J₆₀` is at
most the sum of the ceilings at the start and the global norm is at most `(A∘ + A₊)²`. -/
theorem ordLegs_tests {k : ℕ} {δk δn Cinit i A0 Ap lamA lamOp s C₀ H env : ℝ}
    {d : RespData l} {G : Spatial.CellGrid l} {Hc Hp : ℕ → ℝ} (hA0 : 0 ≤ A0) (hAp : 0 ≤ Ap)
    (hlam : 0 ≤ lamA) (hs : i ≤ s) (hp0 : 0 ≤ Hp 0) (hp60 : 0 ≤ Hp 60) (hc : ∀ a, 0 ≤ d.mass a)
    (h : NodeTests (legSched k δk δn Cinit i A0 Ap lamA lamOp) d s i G C₀ {0, 60, 120} Hc
      (Function.update Hp 120 H) env) :
    d.J 0 + d.J 60 ≤ Hc 0 + Hp 0 + (Hc 60 + Hp 60) ∧ GlobalNorm d ((A0 + Ap) ^ 2) := by
  have hceil : ∀ {a b : ℝ}, 0 ≤ b → ceilH a b i s ≤ a + b := fun {a b} hb => by
    unfold ceilH
    have : Real.exp (-(s - i) / 100) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith [mul_le_mul_of_nonneg_left this hb]
  constructor
  · have h0 := h.1 0 (by simp)
    have h60 := h.1 60 (by simp)
    rw [Function.update_of_ne (by norm_num)] at h0 h60
    exact add_le_add (h0.trans (hceil hp0)) (h60.trans (hceil hp60))
  · refine continuationTheoremSteps_globalNorm_mono (fun S hS x => (h.2.1.2 S hS).1 x) ?_ hc
    change (A0 + Ap * Real.exp (-(lamA * (max s i - i)))) ^ 2 ≤ _
    have h1 : Real.exp (-(lamA * (max s i - i))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ lamA * (max s i - i) := mul_nonneg hlam (by linarith [le_max_right s i])
      linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hAp
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2

/-- `1/h_s = 𝔪²e^s` at a state, `𝔪 = 1/γ`. -/
theorem ordLegs_inv_h (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p : (Site l → ℝ) × ℝ) :
    1 / (stateData' H0 E γ p).h = (1 / γ) ^ 2 * Real.exp p.2 := by
  change 1 / (remVar γ p.2 / (1 / γ)) = _
  unfold remVar
  rw [Real.exp_neg]
  have := Real.exp_pos p.2
  field_simp

/-- The bounds that put an alive node in the margin guard of the guard `(1/8, c, H, K_V, c)`: the
gap `3/32`, cell masses at most `m_hi` on a `(1/2, 2)` grid with `144m_hi ≤ K_V`,
`J₀ + J₆₀ ≤ 2S` with `8S ≤ c`, the global norm `A² + e`, `e ≤ 1`, with `A + 1 ≤ H`, the field and
`1/h` at most `l²/2`. -/
theorem ordLegs_inner {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (r : Run l n Ωs) (ω : GridSpace (Site l) n Ωs) (j : ℕ) (G : Spatial.CellGrid l)
    {c H KV A mhi S e : ℝ} (hgp : r.gp = ⟨1 / 8, c, H, KV, c⟩) (hγ : 0 < r.γ) (hγ1 : r.γ ≤ 1)
    (hR : RealSym (r.H0 ω)) (hdom : ((r.st ω j).2, r.t j) ∈ rootDomain' (r.H0 ω) r.E r.γ)
    (hgap : OpNormLe (analyticQ (r.dat ω j).G (r.dat ω j).β) (3 / 32)) (hmhi : 0 ≤ mhi)
    (hG : G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / r.γ) (r.t j)))
    (hmass : ∀ I, G.cellMass (r.dat ω j).mass I ≤ mhi) (hKV : 144 * mhi ≤ KV)
    (hJ : (r.dat ω j).J 0 + (r.dat ω j).J 60 ≤ 2 * S) (hS : 0 ≤ S) (hSc : 8 * S ≤ c)
    (hc : 2 * (2 ^ 40 + 2 * 3 ^ 40 / (1 - 2 ^ (-19 : ℝ)) * Real.sqrt (KV / 2 * (2 * S))) ≤ c)
    (hGN : GlobalNorm (r.dat ω j) (A ^ 2 + e)) (he : e ≤ 1) (hA : 1 ≤ A) (hAH : A + 1 ≤ H)
    (hF : ∀ a, ‖(r.dat ω j).ν a‖ + 1 / (r.dat ω j).y a ≤ (l : ℝ) ^ 2 / 2)
    (hh : (1 / r.γ) ^ 2 * Real.exp (r.t j) ≤ (l : ℝ) ^ 2 / 2) :
    (r.st ω j).2 ∈ innerGuard r ω (r.k₀ + j) := by
  obtain ⟨⟨hcp, -, hD0, hP⟩, hh0⟩ := uniform_state_markov hR hγ hdom
  have hcp' : ∀ a, 0 < (r.dat ω j).mass a := hcp
  have hD0' : ∀ a b, 0 ≤ (r.dat ω j).D a b := hD0
  have hP' : ∀ a, ∑ b, (r.dat ω j).P a b = 1 := fun a => by
    rw [← hP a]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hJ0 := detect_J_nonneg (r.dat ω j) hcp' 0
  have hJ60 := detect_J_nonneg (r.dat ω j) hcp' 60
  have hell : ellOf (r.dat ω j) = Spatial.ellAt (1 / r.γ) (r.t j) :=
    Spatial.empiricalLineRun_ellOf (r.H0 ω) r.E hγ _
  have hcap : MassCap (r.dat ω j) (KV / 2) := by
    have h1 := massCap_of_cells (1 / 2) 2 mhi (by norm_num) hmhi l (r.dat ω j) G hcp' hh0
      (by rw [hell]; exact i9_ell_one hγ hγ1 (chain_time_nonneg r.g _)) (by rw [hell]; exact hG)
      hmass
    exact continuationTheoremSteps_massCap_mono h1 (by linarith)
  have hinv := ordLegs_inv_h (r.H0 ω) r.E hγ ((r.st ω j).2, r.t j)
  have hh1 : 1 / (r.dat ω j).h ≤ (l : ℝ) ^ 2 / 2 := hinv.trans_le hh
  unfold innerGuard
  rw [hgp]
  refine ⟨⟨hdom, ⟨?_, ?_, ?_, ?_, hcap, ?_⟩, hF⟩, hh1⟩
  · exact continuationTheoremSteps_opNorm_mono hgap (by norm_num) (by norm_num)
  · change (r.dat ω j).J 0 ≤ c / 2
    linarith
  · intro x
    refine (hGN _ (Set.mem_insert _ _) x).trans (mul_le_mul_of_nonneg_right ?_
      (continuationTheoremSteps_wNorm_nonneg _ (fun a => (hcp' a).le) x))
    change A ^ 2 + e ≤ (H - 1 / 2) ^ 2
    nlinarith
  · refine (highClosure_I40 (r.dat ω j) (KV / 2) (2 * S) hcp' hD0' hP' hcap (by linarith)).trans ?_
    change _ ≤ c / 2
    linarith
  · have := sq_nonneg (l : ℝ)
    exact hh1.trans (by linarith)

end Node

/-! ### The guard facts at the nodes of the legs

A node of a leg is *good* when the leg is alive there and its potential lies in the guard; the
draws are bounded on the grid. -/

section Good

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Node `k` of leg `i` is alive and its potential lies in the guard. -/
def ordLegs_AG (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (i k : ℕ) : Prop :=
  ((R.leg i).st ω k).1 = true ∧ ((R.leg i).st ω k).2 ∈ (R.leg i).guard ω (R.ret i + k)

/-- A good node with a bounded draw has an alive successor. -/
theorem ordLegs_next (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs) (i k : ℕ)
    (hG : ordLegs_AG R ω i k) (hx : ∀ y, |drawAt ω (R.ret i + k) y| ≤ (R.leg 0).x) :
    ((R.leg i).st ω (k + 1)).1 = true := by
  have hk : (R.leg i).k₀ = R.ret i := hR.2.1 i
  have hxi : (R.leg i).x = (R.leg 0).x := (hR.2.2.1 i).2.2.2.2
  unfold Run.st
  have h2 := hG.2
  rw [← hk] at h2
  rw [Spatial.empiricalStep_move _ _ _ _ _ _ ω k ⟨hG.1, h2⟩
    (fun y => by rw [hk, hxi]; exact hx y)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- An alive node has alive predecessors. -/
theorem ordLegs_alive_le (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (i : ℕ) {k k' : ℕ}
    (h : ((R.leg i).st ω k).1 = true) (hk : k' ≤ k) : ((R.leg i).st ω k').1 = true := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · exact (Spatial.empiricalStep_alive _ _ _ _ _ _ ω k h k' hlt).1.1
  · exact h

/-- With good legs before `p` up to their end nodes, a leg `p` alive at its node `j` is alive
through leg `p` up to the absolute node `ret p + j`. -/
theorem ordLegs_aliveTo_of (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs)
    {p j : ℕ} (hpn : R.ret p < n)
    (hfull : ∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k)
    (hdraw : ∀ k, R.ret 0 ≤ k → k < n → ∀ y, |drawAt ω k y| ≤ (R.leg 0).x)
    (hj : ((R.leg p).st ω j).1 = true) : R.AliveTo ω p (R.ret p + j) := by
  have hret : StrictMono R.ret := hR.1
  intro i' hi' j' h1 h2
  split_ifs at h2 with hlt
  · have hlen : R.ret i' < R.ret (i' + 1) := hret (Nat.lt_succ_self i')
    rcases h2.lt_or_eq with hl | he
    · exact (hfull i' hlt _ (by omega)).1
    · have hle : R.ret (i' + 1) ≤ R.ret p := hret.monotone (by omega)
      have e : j' - R.ret i' = (R.ret (i' + 1) - R.ret i') + 1 := by omega
      rw [e]
      refine ordLegs_next R hR ω i' _ (hfull i' hlt _ le_rfl) fun y => ?_
      rw [show R.ret i' + (R.ret (i' + 1) - R.ret i') = R.ret (i' + 1) by omega]
      exact hdraw _ (hret.monotone (Nat.zero_le _)) (lt_of_le_of_lt hle hpn) y
  · obtain rfl : i' = p := by omega
    exact ordLegs_alive_le R ω _ hj (by
      have := h2.trans (min_le_right _ _)
      omega)

/-- A good node of a leg before its end node is active for the track of the legs. -/
theorem ordLegs_actAt (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs) (v q : ℕ)
    (hq : q ≤ R.J) (h1 : R.ret q ≤ R.ret 0 + v) (h2 : R.ret 0 + v < R.ret (q + 1))
    (hG : ordLegs_AG R ω q (R.ret 0 + v - R.ret q)) : R.ActAt ω v := by
  have hret : StrictMono R.ret := hR.1
  have hidx : R.legIdx (R.ret 0 + v) = q := ordLegs_legIdx_eq R hret hq h1 h2
  have hk : (R.leg q).k₀ = R.ret q := hR.2.1 q
  obtain ⟨hE, hγ, hgp, hg, hx⟩ := hR.2.2.1 q
  unfold LegRun.ActAt
  rw [hidx]
  unfold ordLegs_AG Run.st Run.guard at hG
  rw [hE, hγ, hgp, hg, hx, hk] at hG
  exact hG

/-- With good legs before `p` and the first `J` nodes of leg `p` good, every node of the track
below `ret p − ret 0 + J` is active and the leg in force there is alive through the next node. -/
theorem ordLegs_feeds (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs) {p J : ℕ}
    (hp : p < R.J) (hJ : J ≤ R.ret (p + 1) - R.ret p) (hpn : R.ret (p + 1) < n)
    (hfull : ∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k)
    (hpart : ∀ k < J, ordLegs_AG R ω p k)
    (hdraw : ∀ k, R.ret 0 ≤ k → k < n → ∀ y, |drawAt ω k y| ≤ (R.leg 0).x) :
    ∀ v, v < R.ret p - R.ret 0 + J →
      R.ActAt ω v ∧ R.AliveTo ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v + 1) := by
  intro v hv
  have hret : StrictMono R.ret := hR.1
  have h0p : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le _)
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have hlt : R.ret 0 + v < R.ret (p + 1) := by omega
  obtain ⟨hqJ, hq1, hq2⟩ := ordLegs_legIdx_spec R hret (k := R.ret 0 + v) (by omega)
    (hlt.trans (hret (by omega)))
  set q := R.legIdx (R.ret 0 + v) with hqd
  have hqp : q ≤ p := by
    by_contra h
    have := hret.monotone (show p + 1 ≤ q by omega)
    omega
  set k := R.ret 0 + v - R.ret q with hk
  have e1 : R.ret 0 + v + 1 = R.ret q + (k + 1) := by omega
  rcases lt_or_eq_of_le hqp with hlt' | heq
  · have hqlen : R.ret (q + 1) ≤ R.ret p := hret.monotone (by omega)
    have hklen : k < R.ret (q + 1) - R.ret q := by omega
    have hG := hfull q hlt' k hklen.le
    refine ⟨ordLegs_actAt R hR ω v q hqJ hq1 hq2 hG, ?_⟩
    rw [e1]
    have hqp' : R.ret q ≤ R.ret p := hret.monotone hlt'.le
    refine ordLegs_aliveTo_of R hR ω (p := q) (j := k + 1) (hqp'.trans_lt (hpp.trans hpn))
      (fun q' hq' => hfull q' (hq'.trans hlt')) hdraw ?_
    exact (hfull q hlt' (k + 1) (by omega)).1
  · have hkJ : k < J := by
      have e3 : R.ret q = R.ret p := congrArg R.ret heq
      have hk' : k = R.ret 0 + v - R.ret q := hk
      omega
    have hG := hpart k hkJ
    rw [← heq] at hG
    refine ⟨ordLegs_actAt R hR ω v q hqJ hq1 hq2 hG, ?_⟩
    rw [e1]
    refine ordLegs_aliveTo_of R hR ω (by rw [heq]; omega)
      (fun q' hq' => hfull q' (by omega)) hdraw ?_
    refine ordLegs_next R hR ω q k hG fun y => hdraw _ (by omega) (by omega) y

/-- Legs before `i` good up to their end nodes: the return `i` is reached before the joint
stop. -/
theorem ordLegs_reach (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs) {i : ℕ}
    (hi : i ≤ R.J) (hin : R.ret i < n)
    (hfull : ∀ q < i, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k)
    (hdraw : ∀ k, R.ret 0 ≤ k → k < n → ∀ y, |drawAt ω k y| ≤ (R.leg 0).x) :
    R.ret i - R.ret 0 ≤ R.uStop ω := by
  have hret : StrictMono R.ret := hR.1
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · omega
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have h0p : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le _)
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have hcap : R.ret (p + 1) - R.ret 0 ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    have h1 : R.ret (p + 1) ≤ R.ret (R.J + 1) := hret.monotone (by omega)
    have h2 := le_min h1 hin.le
    omega
  by_contra hc
  have hu : R.uStop ω ≤ R.ret (p + 1) - R.ret 0 - 1 := by omega
  unfold LegRun.uStop at hu
  rw [firstBad_le_iff] at hu
  rcases hu with hu | ⟨v, hv, -, hb⟩
  · omega
  refine hb (ordLegs_feeds R hR ω (p := p) (J := R.ret (p + 1) - R.ret p) (by omega) le_rfl hin
    (fun q hq => hfull q (by omega)) (fun k hk => hfull p (by omega) k hk.le) hdraw v
    (by omega)).2

end Good

/-! ### The band up to a node -/

section Band

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The band (9.2), (6.1) at every track node up to `K`, from the band at node `0`, the leg in
force alive through the next node at the nodes up to `K`, the events `G_j` at the returns up to
node `ret 0 + K`, and the failure events of (18.4) [re:masses] and (6.1). -/
theorem ordLegs_band (R : LegRun l n Ωs) (hret : StrictMono R.ret)
    (Gr : ℕ → Spatial.CellGrid l) (m : ℂ) (ρ₁ η ηd : ℝ) (rate : ℕ → ℝ)
    (Gj : ℕ → Set (GridSpace (Site l) n Ωs)) (ω : GridSpace (Site l) n Ωs) (K : ℕ)
    (hKJ : R.ret 0 + K < R.ret (R.J + 1))
    (hal : ∀ v ≤ K, R.AliveTo ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v + 1))
    (hGj : ∀ i', R.ret (i' + 1) ≤ R.ret 0 + K → ω ∈ Gj i') (hband0 : uniform_band R m ρ₁ η 0 ω)
    (hrate : ∀ i' ≤ R.J, rate i' ≤ 1 / 4) (hηd : ηd ≤ η)
    (hMR : ¬ ∃ i' ≤ R.J, ∃ j, R.ret i' ≤ j ∧ j ≤ R.ret (i' + 1) ∧ (∀ i'' < i', ω ∈ Gj i'') ∧
      R.AliveTo ω i' j ∧ ¬ EmpErr (R.datAt ω i' j) m ρ₁ (rate i'))
    (hMD : ¬ ∃ i' ≤ R.J, ∃ j, R.ret i' ≤ j ∧ j ≤ R.ret (i' + 1) ∧ R.AliveTo ω i' j ∧
      ¬ (R.legTrack Gr ω).MassDrift ηd (j - R.ret 0)) :
    ∀ j ≤ K, uniform_band R m ρ₁ η j ω := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjK
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · rw [hj0]
      exact hband0
    obtain ⟨p, hp⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
    rw [hp]
    have hpK : p + 1 ≤ K := by omega
    have hidx : ∀ v ≤ K, R.legIdx (R.ret 0 + v) ≤ R.J ∧ R.ret (R.legIdx (R.ret 0 + v)) ≤
        R.ret 0 + v ∧ R.ret 0 + v < R.ret (R.legIdx (R.ret 0 + v) + 1) := fun v hv =>
      ordLegs_legIdx_spec R hret (by omega) (by omega)
    obtain ⟨hi₂J, hi₂lo, hi₂hi⟩ := hidx p (by omega)
    have hal2 : R.AliveTo ω (R.legIdx (R.ret 0 + p)) (R.ret 0 + (p + 1)) := by
      have := hal p (by omega)
      rwa [show R.ret 0 + p + 1 = R.ret 0 + (p + 1) by omega] at this
    have hpidx : R.ret 0 + (p + 1) - 1 = R.ret 0 + p := by omega
    have hGlt : ∀ i'', R.ret (i'' + 1) ≤ R.ret 0 + (p + 1) → ω ∈ Gj i'' := fun i'' hle =>
      hGj i'' (hle.trans (by omega))
    have hE2 : EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (p + 1) - 1)) (R.ret 0 + (p + 1))) m ρ₁
        (1 / 4) := by
      by_contra hE2
      refine hMR ⟨R.legIdx (R.ret 0 + p), hi₂J, R.ret 0 + (p + 1), by omega, by omega,
        fun i' hi' => hGlt i' ?_, hal2, fun hE => hE2 ?_⟩
      · exact ((hret.monotone (show i' + 1 ≤ R.legIdx (R.ret 0 + p) by omega)).trans hi₂lo).trans
          (by omega)
      · rw [hpidx]
        exact i9_empErr_mono hE (hrate _ hi₂J)
    have hE1 : EmpErr (R.datAt ω (R.legIdx (R.ret 0 + (p + 1))) (R.ret 0 + (p + 1))) m ρ₁
        (1 / 4) := by
      by_contra hE1
      obtain ⟨hi₁J, hi₁lo, hi₁hi⟩ := hidx (p + 1) hpK
      have hal1 : R.AliveTo ω (R.legIdx (R.ret 0 + (p + 1))) (R.ret 0 + (p + 1)) :=
        ordLegs_aliveTo_mono R (hal (p + 1) hpK) (by omega)
      refine hMR ⟨R.legIdx (R.ret 0 + (p + 1)), hi₁J, R.ret 0 + (p + 1), hi₁lo, hi₁hi.le,
        fun i' hi' => hGlt i' ?_, hal1, fun hE => hE1 (i9_empErr_mono hE (hrate _ hi₁J))⟩
      exact (hret.monotone (show i' + 1 ≤ R.legIdx (R.ret 0 + (p + 1)) by omega)).trans hi₁lo
    refine ⟨hE1, hE2, fun v hv hnr a => ?_⟩
    have hMDt : (R.legTrack Gr ω).MassDrift ηd (R.ret 0 + (p + 1) - R.ret 0) := by
      by_contra h
      exact hMD ⟨R.legIdx (R.ret 0 + p), hi₂J, R.ret 0 + (p + 1), by omega, by omega, hal2, h⟩
    rw [show R.ret 0 + (p + 1) - R.ret 0 = p + 1 by omega] at hMDt
    have hnr' : ∀ j ∈ (R.legTrack Gr ω).ret, ¬ (v < j ∧ j < p + 1) := by
      intro j' hj'
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hj'
      exact hnr i' (Finset.mem_range.1 hi')
    have h := hMDt v (p + 1) hv le_rfl hnr' a
    have hΔ : 0 ≤ gridTime (R.leg 0).g (R.ret 0 + (p + 1)) -
        gridTime (R.leg 0).g (R.ret 0 + v) := sub_nonneg.2 (chain_time_mono _ (by omega))
    change |Real.log ((R.datAt ω (R.legIdx (R.ret 0 + (p + 1) - 1)) (R.ret 0 + (p + 1))).mass a /
        (R.datAt ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v)).mass a) +
      (gridTime (R.leg 0).g (R.ret 0 + (p + 1)) - gridTime (R.leg 0).g (R.ret 0 + v))| ≤
      ηd * (1 + (gridTime (R.leg 0).g (R.ret 0 + (p + 1)) -
        gridTime (R.leg 0).g (R.ret 0 + v))) at h
    exact h.trans (mul_le_mul_of_nonneg_right hηd (by linarith))

end Band

/-! ### The comparisons at one node -/

section Comp

variable {l : ℕ} [NeZero l]

/-- (6.14) up to node `k` passes from a track to the track stopped at the incoming trace of a
node `k' ≥ k`, `k' > 0`, with the same error (§6.2.1 [sc-B3-1]). -/
theorem ordLegs_stop_compare (T : Spatial.Track l) {e : ℝ} {k k' K : ℕ} (h0 : 0 < k')
    (hkk : k ≤ k') (hkK : k ≤ K) (h : T.CompareHyp e K) : (trackStopAt T k').CompareHyp e k := by
  have hd : ∀ j, j < k' → (trackStopAt T k').dat j = T.dat j := fun j hj =>
    ordLegs_stop_dat T (by omega)
  have hadm : ∀ t ≤ k, ∀ z, (trackStopAt T k').Admissible t z ↔ T.Admissible t z := by
    intro t ht z
    refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj0 hjt => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j hj0 hjt => ?_⟩⟩
    · have h := h2 j hj0 hjt
      rw [hd j (by omega)] at h
      exact h
    · rw [hd j (by omega)]
      exact h2 j hj0 hjt
  have hact : ∀ t ≤ k, ∀ z, (trackStopAt T k').action t z = T.action t z := by
    intro t ht z
    unfold Spatial.Track.action
    rw [hd 0 h0]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd j (by have := Finset.mem_range.1 hj; omega)]
    rfl
  have hmart : ∀ t ≤ k, ∀ w z, (trackStopAt T k').gridMart t w z = T.gridMart t w z := by
    intro t ht w z
    unfold Spatial.Track.gridMart
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd j (by have := Finset.mem_range.1 hj; omega)]
    rfl
  have hjump : ∀ t ≤ k, ∀ w z, (trackStopAt T k').jumpPair t w z = T.jumpPair t w z := by
    intro t ht w z
    unfold Spatial.Track.jumpPair
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    rw [hd j (by omega)]
    rfl
  intro t ht0 htk w z hw hz
  rw [hmart t htk, hjump t htk, hact t htk, hact t htk]
  exact h t ht0 (htk.trans hkK) w z ((hadm t htk w).1 hw) ((hadm t htk z).1 hz)

/-- The comparisons `LegComp` at the data of node `k` of a track stopped at the incoming trace of
a node `K ∈ {k, k + 1}`, at every accuracy of `W` (§9.2.4 [sc-B19-12], §6.1.3): from the node
comparisons of each accuracy, whose basic data, (6.1) and returns (6.2) hold up to `K` for the
stopped track, and from (6.14) for the track up to a node `K' ≥ k`. -/
theorem ordLegs_comp (κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε : ℝ) (W : Finset ℝ)
    (hW : (1 : ℝ) ∈ W) (RsF e0F η0F Λ0F Rst : ℝ → ℝ) (hκ : κm ≤ 1 / 2 ∧ 2 ≤ κp)
    (hNC : ∀ w ∈ W, ∀ (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η0F w → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ0F w → T.Returns m κm κp 1 Λ lam k → 0 ≤ e → e ≤ e0F w →
      T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w})
    (hRst : ∀ w ∈ W, Rst w = RsF w) (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ)
    (K k K' : ℕ) (hm : 0 ≤ m) (hcons : T.Consistent) (hs : ∀ j < k, T.s j < T.s (j + 1))
    (hs1 : ∀ j < k, T.s (j + 1) - T.s j ≤ 1) (hsk : K = k + 1 → T.s k ≤ T.s (k + 1))
    (hkK : k ≤ K) (hK0 : 0 < K) (hK1 : K ≤ k + 1)
    (hB : (trackStopAt T K).BasicHyp m κm κp mlo mhi bin Bin J0 J60 K) (hη0 : 0 ≤ η)
    (hηW : ∀ w ∈ W, η ≤ η0F w) (hMD : (trackStopAt T K).MassDrift η K) (hΛ0 : 0 ≤ Λ)
    (hΛW : ∀ w ∈ W, Λ ≤ Λ0F w) (hlam : ∀ j, 0 ≤ lam j)
    (hRet : (trackStopAt T K).Returns m κm κp 1 Λ lam K) (he0 : 0 ≤ e)
    (heW : ∀ w ∈ W, e ≤ e0F w) (hCH : T.CompareHyp e K') (hkK' : k ≤ K') (d : RespData l)
    (hd : Spatial.SpatialData.ofResp d = (trackStopAt T K).dat k) (hh : 0 < d.h)
    (hℓ : ellOf d = Spatial.ellAt m (T.s k)) :
    ∀ G : Spatial.CellGrid l, G.Comparable (1 / 2) 2 (ellOf d) →
      LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε Rst W := by
  have hcons' := ordLegs_stop_consistent hcons K
  have hCH' := ordLegs_stop_compare T hK0 hkK hkK' hCH
  have key : (trackStopAt T K).BasicHyp m κm κp mlo mhi bin Bin J0 J60 k ∧
      (trackStopAt T K).MassDrift η k ∧ (trackStopAt T K).Returns m κm κp 1 Λ lam k := by
    rcases eq_or_lt_of_le hkK with h | h
    · subst h
      exact ⟨hB, hMD, hRet⟩
    · have hK : K = k + 1 := by omega
      rw [hK] at hB hMD hRet ⊢
      exact ⟨ordLegs_basic_pred _ hm (hsk hK) hB, ordLegs_drift_pred _ hMD,
        ordLegs_returns_pred _ hlam hRet⟩
  obtain ⟨hB', hMD', hRet'⟩ := key
  intro G hG
  have hℓ0 : 0 ≤ ellOf d := by unfold ellOf; positivity
  have hGκ := ordLegs_comparable_mono G hℓ0 hκ.1 hκ.2 hG
  have hw : ∀ w ∈ W, LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w} :=
    fun w hw => hNC w hw (trackStopAt T K) m η Λ e lam k hcons' hs hs1 hB' hη0 (hηW w hw)
      hMD' hΛ0 (hΛW w hw) hRet' he0 (heW w hw) hCH' d hd hh hℓ G hGκ
  refine ⟨(hw 1 hW).1, fun w hwW => ?_⟩
  have h := (hw w hwW).2 w (Finset.mem_singleton_self w)
  rw [hRst w hwW]
  exact h

end Comp

/-! ### The facts at a node of a leg -/

section NodeA

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The first index of a predicate is beyond `K` when the predicate fails below `K ≤ j_max`. -/
theorem ordLegs_le_firstBad (bad : ℕ → GridSpace (Site l) n Ωs → Prop) {jmax K : ℕ}
    {ω : GridSpace (Site l) n Ωs} (hK : K ≤ jmax) (h : ∀ v < K, ¬ bad v ω) :
    K ≤ firstBad bad jmax ω := by
  by_contra hc
  have h1 : firstBad bad jmax ω ≤ K - 1 := by omega
  rw [firstBad_le_iff] at h1
  rcases h1 with h1 | ⟨v, hv, -, hb⟩
  · omega
  · exact h v (by omega) hb

/-- The stopped index `τ°` of the track of the legs reaches the node `K ≤ ret (p + 1) − ret 0`
when the leg in force is active and alive through the next node and the band holds below `K`, and
no return `1, …, p` is forbidden (§18.2 [re:uniform]). -/
theorem ordLegs_le_tau (R : LegRun l n Ωs) (hR : R.OK)
    (Bd : ℕ → Set (GridSpace (Site l) n Ωs)) (m : ℂ) (ρ₁ η : ℝ)
    (ω : GridSpace (Site l) n Ωs) {p K : ℕ} (hp : p < R.J) (hn : R.ret R.J < n)
    (hK : K ≤ R.ret (p + 1) - R.ret 0) (hact : ∀ v < K, R.ActAt ω v)
    (hal : ∀ v < K, R.AliveTo ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v + 1))
    (hband : ∀ v < K, uniform_band R m ρ₁ η v ω) (hfree : ∀ i, 1 ≤ i → i ≤ p → ω ∉ Bd i) :
    K ≤ uniform_tauCirc R Bd m ρ₁ η ω := by
  have hret : StrictMono R.ret := hR.1
  have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
  have hJ1 : R.ret R.J ≤ R.ret (R.J + 1) := hret.monotone (Nat.le_add_right _ 1)
  have hcap : K ≤ min (R.ret (R.J + 1)) n - R.ret 0 := by
    have := le_min (hpJ.trans hJ1) (hpJ.trans hn.le)
    omega
  have hcapJ : K ≤ min (R.ret R.J) n - R.ret 0 := by
    have := le_min hpJ (hpJ.trans hn.le)
    omega
  have hU : K ≤ R.uStop ω :=
    ordLegs_le_firstBad _ hcap fun v hv => not_not.2 (hal v hv)
  unfold uniform_tauCirc
  refine le_min ?_ (le_min ?_ (le_min ?_ hcapJ))
  · unfold uniform_tauFlat
    exact le_min (ordLegs_le_firstBad _ hcap fun v hv => not_not.2 (hact v hv)) (by omega)
  · obtain ⟨hσ0, hσ1⟩ := (leg_tauCirc_sigma R Bd).choose_spec
    unfold uniform_sigmaG
    classical
    by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ R.J ∧ ω ∈ Bd i
    · obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
      have hmin : ∀ i', 1 ≤ i' → i' < Nat.find hex → ω ∉ Bd i' := fun i' a b c =>
        Nat.find_min hex b ⟨a, by omega, c⟩
      rw [hσ1 ω _ h1 h2 h3 hmin]
      have hlt : p < Nat.find hex := by
        by_contra h
        exact hfree _ h1 (by omega) h3
      have := hret.monotone (show p + 1 ≤ Nat.find hex by omega)
      omega
    · rw [hσ0 ω fun i a b c => hex ⟨i, a, b, c⟩]
      exact hcap
  · unfold uniform_sigmaB
    exact ordLegs_le_firstBad _ hcapJ fun v hv => not_not.2 (hband v hv)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- (6.14) is monotone in its error and passes to earlier nodes. -/
theorem ordLegs_compare_mono (T : Spatial.Track l) {e e' : ℝ} {k k' : ℕ}
    (h : T.CompareHyp e k) (he : e ≤ e') (hk : k' ≤ k) : T.CompareHyp e' k' :=
  fun t ht htk w z hw hz =>
    (h t ht (htk.trans hk) w z hw hz).trans
      (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))

/-- *The facts at a node.* At a node `j` of a leg `p < J` that is alive, with the earlier legs and
the earlier nodes of leg `p` in the guard: off the failure events of line 2 of (6.23), of (18.4)
[re:masses] and of (6.1), and with (6.14) up to `τ°`, the gap is at most `3/32`, (9.2) holds with
error `1/4`, and, when the node is in the guard or ends the leg, the comparisons `LegComp` with the
original entrance hold on every grid `(1/2, 2)`-comparable at the node scale (§6.1.3, §9.2.4
[sc-B19-12], §18.2 [re:uniform]). -/
theorem ordLegs_node
    (κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε η₀ Λ e₀ : ℝ) (W : Finset ℝ)
    (hW : (1 : ℝ) ∈ W) (RsF e0F η0F Λ0F Rst : ℝ → ℝ) (hκ : κm ≤ 1 / 2 ∧ 2 ≤ κp)
    (hNC : ∀ w ∈ W, ∀ (T : Spatial.Track l) (m η Λ e : ℝ) (lam : ℕ → ℝ) (k : ℕ),
      T.Consistent → (∀ j < k, T.s j < T.s (j + 1)) → (∀ j < k, T.s (j + 1) - T.s j ≤ 1) →
      T.BasicHyp m κm κp mlo mhi bin Bin J0 J60 k → 0 ≤ η → η ≤ η0F w → T.MassDrift η k →
      0 ≤ Λ → Λ ≤ Λ0F w → T.Returns m κm κp 1 Λ lam k → 0 ≤ e → e ≤ e0F w →
      T.CompareHyp e k →
      ∀ d : RespData l, Spatial.SpatialData.ofResp d = T.dat k → 0 < d.h →
        ellOf d = Spatial.ellAt m (T.s k) → ∀ G : Spatial.CellGrid l,
          G.Comparable κm κp (ellOf d) →
          LegComp d (ellOf d) G κm κp mlo' mhi' b' B' Cε (fun _ => RsF w) {w})
    (hRst : ∀ w ∈ W, Rst w = RsF w) (hη₀ : 0 ≤ η₀) (hηW : ∀ w ∈ W, η₀ ≤ η0F w) (hΛ0 : 0 ≤ Λ)
    (hΛW : ∀ w ∈ W, Λ ≤ Λ0F w) (he₀ : 0 ≤ e₀) (heW : ∀ w ∈ W, e₀ ≤ e0F w)
    (R : LegRun l n Ωs) (hR : R.OK) (hγ : 0 < (R.leg 0).γ) (hn : R.ret R.J < n)
    (Gr : ℕ → Spatial.CellGrid l) (lam : ℕ → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (Bd Gj : ℕ → Set (GridSpace (Site l) n Ωs)) (ω : GridSpace (Site l) n Ωs) (m : ℂ)
    (ρ₁ ηd : ℝ)
    (hdraw : ∀ k, R.ret 0 ≤ k → k < n → ∀ y, |drawAt ω k y| ≤ (R.leg 0).x)
    (hcons : (R.legTrack Gr ω).Consistent)
    (hsn : ∀ j, R.ret 0 + j < n → (R.legTrack Gr ω).s j < (R.legTrack Gr ω).s (j + 1) ∧
      (R.legTrack Gr ω).s (j + 1) - (R.legTrack Gr ω).s j ≤ 1)
    (hstop : ∀ k, R.ret 0 + k ≤ R.ret R.J → (∀ j < k, R.ActAt ω j) →
      (∀ j < k, uniform_band R m ρ₁ (η₀ / 2) j ω) →
      (∀ i, 1 ≤ i → R.ret i - R.ret 0 < k → ω ∉ Bd i) →
      (trackStopAt (R.legTrack Gr ω) k).BasicHyp (1 / (R.leg 0).γ) κm κp mlo mhi bin Bin J0 J60
          k ∧
        (trackStopAt (R.legTrack Gr ω) k).MassDrift η₀ k ∧
        (trackStopAt (R.legTrack Gr ω) k).Returns (1 / (R.leg 0).γ) κm κp 1 Λ lam k)
    (hband0 : uniform_band R m ρ₁ (η₀ / 2) 0 ω) (hηd : ηd ≤ η₀ / 2)
    (hMR : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧
      R.AliveTo ω i j ∧ ¬ EmpErr (R.datAt ω i j) m ρ₁ (1 / 4))
    (hMD : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ R.AliveTo ω i j ∧
      ¬ (R.legTrack Gr ω).MassDrift ηd (j - R.ret 0))
    (hGL : ¬ ∃ i ≤ R.J, ∃ j, R.ret i ≤ j ∧ j ≤ R.ret (i + 1) ∧ (∀ i' < i, ω ∈ Gj i') ∧
      R.AliveTo ω i j ∧ ¬ OpNormLe (R.legQ ω i j) (3 / 32))
    (hCH : (R.legTrack Gr ω).CompareHyp e₀ (uniform_tauCirc R Bd m ρ₁ (η₀ / 2) ω))
    (p : ℕ) (hp : p < R.J) (j : ℕ) (hj : j ≤ R.ret (p + 1) - R.ret p)
    (hfull : ∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k)
    (hpart : ∀ k < j, ordLegs_AG R ω p k) (halive : ((R.leg p).st ω j).1 = true)
    (hGjp : ∀ i' < p, ω ∈ Gj i') (hfree : ∀ i, 1 ≤ i → i ≤ p → ω ∉ Bd i) :
    OpNormLe (R.legQ ω p (R.ret p + j)) (3 / 32) ∧
      EmpErr (R.datAt ω p (R.ret p + j)) m ρ₁ (1 / 4) ∧
      ((j < R.ret (p + 1) - R.ret p → ordLegs_AG R ω p j) → ∀ G : Spatial.CellGrid l,
        G.Comparable (1 / 2) 2 (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) →
        LegComp ((R.leg p).dat ω j) (Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j)) G κm κp
          mlo' mhi' b' B' Cε Rst W) := by
  have hret : StrictMono R.ret := hR.1
  have h0p : R.ret 0 ≤ R.ret p := hret.monotone (Nat.zero_le _)
  have hpp : R.ret p < R.ret (p + 1) := hret (Nat.lt_succ_self p)
  have hpJ : R.ret (p + 1) ≤ R.ret R.J := hret.monotone hp
  have hpn : R.ret p < n := hpp.trans_le (hpJ.trans hn.le)
  have hal : R.AliveTo ω p (R.ret p + j) := ordLegs_aliveTo_of R hR ω hpn hfull hdraw halive
  refine ⟨?_, ?_, fun hguard G hG => ?_⟩
  · by_contra h
    exact hGL ⟨p, hp.le, R.ret p + j, Nat.le_add_right _ _, by omega, hGjp, hal, h⟩
  · by_contra h
    exact hMR ⟨p, hp.le, R.ret p + j, Nat.le_add_right _ _, by omega, hGjp, hal, h⟩
  -- the track node `k` of the leg node and the node `K` where the track is stopped
  obtain ⟨k, hkd⟩ : ∃ k, k = R.ret p - R.ret 0 + j := ⟨_, rfl⟩
  obtain ⟨J', hJ'd⟩ : ∃ J', J' = min (j + 1) (R.ret (p + 1) - R.ret p) := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = R.ret p - R.ret 0 + J' := ⟨_, rfl⟩
  have hk : R.ret 0 + k = R.ret p + j := by omega
  have hJ'N : J' ≤ R.ret (p + 1) - R.ret p := by omega
  have hK1 : K ≤ R.ret (p + 1) - R.ret 0 := by omega
  have hK0 : 0 < K := by omega
  have hkK : k ≤ K := by omega
  have hKk : K ≤ k + 1 := by omega
  have hgood : ∀ k' < J', ordLegs_AG R ω p k' := by
    intro k' hk'
    rcases lt_or_eq_of_le (show k' ≤ j by omega) with h | h
    · exact hpart k' h
    · rw [h]
      exact hguard (by omega)
  have hfeed : ∀ v < K, R.ActAt ω v ∧ R.AliveTo ω (R.legIdx (R.ret 0 + v)) (R.ret 0 + v + 1) := by
    intro v hv
    exact ordLegs_feeds R hR ω hp hJ'N (hpJ.trans_lt hn) hfull hgood hdraw v (by omega)
  have hband : ∀ v < K, uniform_band R m ρ₁ (η₀ / 2) v ω := by
    intro v hv
    refine ordLegs_band R hret Gr m ρ₁ (η₀ / 2) ηd (fun _ => 1 / 4) Gj ω (K - 1) ?_
      (fun v hv => (hfeed v (by omega)).2) (fun i' hi' => hGjp i' ?_) hband0
      (fun _ _ => le_rfl) hηd hMR hMD v (by omega)
    · have := hret.monotone (Nat.le_add_right R.J 1)
      omega
    · by_contra h
      have := hret.monotone (show p + 1 ≤ i' + 1 by omega)
      omega
  have htau : K ≤ uniform_tauCirc R Bd m ρ₁ (η₀ / 2) ω :=
    ordLegs_le_tau R hR Bd m ρ₁ (η₀ / 2) ω hp hn hK1 (fun v hv => (hfeed v hv).1)
      (fun v hv => (hfeed v hv).2) hband hfree
  have hfreeK : ∀ i, 1 ≤ i → R.ret i - R.ret 0 < K → ω ∉ Bd i := by
    intro i hi hlt
    refine hfree i hi ?_
    by_contra h
    have := hret.monotone (show p + 1 ≤ i by omega)
    omega
  obtain ⟨hB, hMDs, hRets⟩ := hstop K (by omega) (fun v hv => (hfeed v hv).1) hband hfreeK
  have hs : ∀ j' < k, (R.legTrack Gr ω).s j' < (R.legTrack Gr ω).s (j' + 1) :=
    fun j' hj' => (hsn j' (by omega)).1
  have hs1 : ∀ j' < k, (R.legTrack Gr ω).s (j' + 1) - (R.legTrack Gr ω).s j' ≤ 1 :=
    fun j' hj' => (hsn j' (by omega)).2
  have hsk : K = k + 1 → (R.legTrack Gr ω).s k ≤ (R.legTrack Gr ω).s (k + 1) := fun _ =>
    chain_time_mono _ (by omega)
  have hdat : (R.leg p).dat ω j = R.datAt ω p (R.ret p + j) := by
    unfold LegRun.datAt
    rw [Nat.add_sub_cancel_left]
  have hd : Spatial.SpatialData.ofResp ((R.leg p).dat ω j) =
      (trackStopAt (R.legTrack Gr ω) K).dat k := by
    rcases lt_or_eq_of_le hkK with h | h
    · rw [ordLegs_stop_dat _ (by omega : k ≠ K)]
      change _ = Spatial.SpatialData.ofResp (R.datAt ω (R.legIdx (R.ret 0 + k)) (R.ret 0 + k))
      have hidx : R.legIdx (R.ret 0 + k) = p :=
        ordLegs_legIdx_eq R hret hp.le (by omega) (by omega)
      rw [hidx, hk, hdat]
    · have e : (trackStopAt (R.legTrack Gr ω) K).dat k = (R.legTrack Gr ω).pre k := by
        rw [h]
        exact Function.update_self _ _ _
      rw [e]
      change _ = Spatial.SpatialData.ofResp
        (R.datAt ω (R.legIdx (R.ret 0 + k - 1)) (R.ret 0 + k))
      have hidx : R.legIdx (R.ret 0 + k - 1) = p :=
        ordLegs_legIdx_eq R hret hp.le (by omega) (by omega)
      rw [hidx, hk, hdat]
  have hγp : 0 < (R.leg p).γ := by rw [(hR.2.2.1 p).2.1]; exact hγ
  have hh : 0 < ((R.leg p).dat ω j).h := ordLegs_dat_h (R.leg p) hγp ω j
  have hℓt : ellOf ((R.leg p).dat ω j) = Spatial.ellAt (1 / (R.leg 0).γ) ((R.leg p).t j) := by
    rw [hdat, uniform_ellOf_datAt R hR hγ (Nat.le_add_right _ _), ordLegs_leg_t R hR]
  have hℓ : ellOf ((R.leg p).dat ω j) =
      Spatial.ellAt (1 / (R.leg 0).γ) ((R.legTrack Gr ω).s k) := by
    rw [hℓt, ordLegs_leg_t R hR]
    change _ = Spatial.ellAt (1 / (R.leg 0).γ) (gridTime (R.leg 0).g (R.ret 0 + k))
    rw [hk]
  rw [← hℓt] at hG ⊢
  exact ordLegs_comp κm κp mlo mhi bin Bin J0 J60 mlo' mhi' b' B' Cε W hW RsF e0F η0F Λ0F Rst hκ
    hNC hRst (R.legTrack Gr ω) (1 / (R.leg 0).γ) η₀ Λ e₀ lam K k K (by positivity) hcons hs hs1
    hsk hkK hK0 hKk hB hη₀ hηW hMDs hΛ0 hΛW hlam hRets he₀ heW
    (ordLegs_compare_mono _ hCH le_rfl htau) hkK _ hd hh hℓ G hG

end NodeA

/-! ### All nodes of all legs -/

section Cover

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- Node `k` of leg `p` is alive and in the margin guard. -/
def ordLegs_In (R : LegRun l n Ωs) (ω : GridSpace (Site l) n Ωs) (p k : ℕ) : Prop :=
  ((R.leg p).st ω k).1 = true ∧ ((R.leg p).st ω k).2 ∈ innerGuard (R.leg p) ω (R.ret p + k)

/-- *The induction on the legs.* Every node of every leg `p < J` is alive in the margin guard,
given that node `0` of leg `0` is, the facts `F` at the alive nodes, the global step from the nodes
of a leg to the common event at its end, the entry at a good return, and the exit bound of one
leg. -/
theorem ordLegs_cover (R : LegRun l n Ωs) (hR : R.OK) (ω : GridSpace (Site l) n Ωs)
    (hn : R.ret R.J < n)
    (hdraw : ∀ k, R.ret 0 ≤ k → k < n → ∀ y, |drawAt ω k y| ≤ (R.leg 0).x)
    (hsub : ∀ p < R.J, ∀ k, ordLegs_In R ω p k → ordLegs_AG R ω p k)
    (hstart : ordLegs_In R ω 0 0) (Good : ℕ → Prop) (F : ℕ → ℕ → Prop)
    (hF : ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p,
      (∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k) →
      (∀ k < j, ordLegs_AG R ω p k) → ((R.leg p).st ω j).1 = true →
      (∀ i' < p, Good (i' + 1)) → F p j)
    (hglob : ∀ p < R.J, R.ret (p + 1) - R.ret 0 ≤ R.uStop ω → (∀ i' < p, Good (i' + 1)) →
      (∀ j < R.ret (p + 1) - R.ret p, ordLegs_AG R ω p j ∧ F p j) →
      F p (R.ret (p + 1) - R.ret p) → Good (p + 1))
    (hentry : ∀ p, p + 1 < R.J → R.ret (p + 1) - R.ret 0 ≤ R.uStop ω →
      (∀ i' < p + 1, Good (i' + 1)) → F (p + 1) 0 → ordLegs_In R ω (p + 1) 0)
    (hexit : ∀ p < R.J, R.ret p - R.ret 0 ≤ R.uStop ω → (∀ i' < p, Good (i' + 1)) →
      ordLegs_In R ω p 0 → ∀ j ≤ R.ret (p + 1) - R.ret p,
      (∀ k < j, ordLegs_AG R ω p k) → ((R.leg p).st ω j).1 = true → (∀ i ≤ j, F p i) →
      ordLegs_In R ω p j) :
    ∀ p < R.J, ∀ j ≤ R.ret (p + 1) - R.ret p, ordLegs_In R ω p j := by
  classical
  have hret : StrictMono R.ret := hR.1
  by_contra hcon
  have hex : ∃ p, p < R.J ∧ ¬ ∀ j ≤ R.ret (p + 1) - R.ret p, ordLegs_In R ω p j := by
    by_contra h
    exact hcon fun p hp => by
      by_contra h'
      exact h ⟨p, hp, h'⟩
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = Nat.find hex := ⟨_, rfl⟩
  have hspec : p₀ < R.J ∧ ¬ ∀ j ≤ R.ret (p₀ + 1) - R.ret p₀, ordLegs_In R ω p₀ j :=
    hp₀ ▸ Nat.find_spec hex
  have hfull : ∀ q < p₀, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k := by
    intro q hq k hk
    have hqJ : q < R.J := hq.trans hspec.1
    refine hsub q hqJ k ?_
    by_contra h
    exact Nat.find_min hex (hp₀ ▸ hq) ⟨hqJ, fun H => h (H k hk)⟩
  have h0 : ∀ p, ((R.leg p).st ω 0).1 = true := fun p => by
    unfold Run.st
    rfl
  have hreach : ∀ i ≤ p₀, R.ret i - R.ret 0 ≤ R.uStop ω := by
    intro i hi
    have hiJ : i ≤ R.J := hi.trans hspec.1.le
    exact ordLegs_reach R hR ω hiJ ((hret.monotone hiJ).trans_lt hn)
      (fun q hq => hfull q (hq.trans_le hi)) hdraw
  have hGood : ∀ p < p₀, Good (p + 1) := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro hp
      have hpJ : p < R.J := hp.trans hspec.1
      have hG : ∀ i' < p, Good (i' + 1) := fun i' hi' => ih i' hi' (hi'.trans hp)
      have hfp : ∀ q < p, ∀ k ≤ R.ret (q + 1) - R.ret q, ordLegs_AG R ω q k :=
        fun q hq => hfull q (hq.trans hp)
      refine hglob p hpJ (hreach (p + 1) hp) hG (fun j hj => ⟨hfull p hp j hj.le, ?_⟩) ?_
      · exact hF p hpJ j hj.le hfp (fun k hk => hfull p hp k (hk.le.trans hj.le))
          (hfull p hp j hj.le).1 hG
      · exact hF p hpJ _ le_rfl hfp (fun k hk => hfull p hp k hk.le) (hfull p hp _ le_rfl).1 hG
  have hG₀ : ∀ i' < p₀, Good (i' + 1) := hGood
  have hstart₀ : ordLegs_In R ω p₀ 0 := by
    rcases Nat.eq_zero_or_pos p₀ with h | h
    · rw [h]
      exact hstart
    · obtain ⟨p, hp⟩ : ∃ p, p₀ = p + 1 := ⟨p₀ - 1, by omega⟩
      rw [hp] at hfull hG₀ hspec hreach ⊢
      exact hentry p hspec.1 (hreach _ le_rfl) hG₀
        (hF (p + 1) hspec.1 0 (Nat.zero_le _) hfull (fun k hk => absurd hk (Nat.not_lt_zero k))
          (h0 _) hG₀)
  refine hspec.2 fun j => ?_
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h]
      exact hstart₀
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hprev : ∀ k < j, ordLegs_AG R ω p₀ k := fun k hk =>
      hsub p₀ hspec.1 k (ih k hk (hk.le.trans hj))
    have hal : ((R.leg p₀).st ω j).1 = true := by
      have hpp : R.ret p₀ < R.ret (p₀ + 1) := hret (Nat.lt_succ_self p₀)
      have hpJ : R.ret (p₀ + 1) ≤ R.ret R.J := hret.monotone hspec.1
      have h0p : R.ret 0 ≤ R.ret p₀ := hret.monotone (Nat.zero_le _)
      rw [hi]
      exact ordLegs_next R hR ω p₀ i (hprev i (by omega))
        (hdraw _ (by omega) (by omega))
    refine hexit p₀ hspec.1 (hreach _ le_rfl) hG₀ hstart₀ j hj hprev hal fun k hk => ?_
    exact hF p₀ hspec.1 k (hk.trans hj) hfull (fun k' hk' => hprev k' (hk'.trans_le hk))
      (ordLegs_alive_le R ω p₀ hal hk) hG₀

end Cover

/-! ### The union, the root domain, the envelope row -/

section Aux

/-- *The union.* If each leg `p < J` fails on `A` with probability at most `(V² + V + 7)V^{−D}P(A)`,
five global events fail on `A` with conditional probability `V^{−D}`, `J + 1 ≤ L`, `L ≥ 4`,
`D ≥ 80`, and every bad point of `A` lies in one of these events, then the bad event fails on `A`
with conditional probability `V^{−75}`, `V = L²`. -/
theorem ordLegs_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : ℕ) (hl : (4 : ℝ) ≤ l)
    (D : ℝ) (hD : 80 ≤ D) (J : ℕ) (hJ : (J : ℝ) + 1 ≤ l) (A Bad : Set Ω) (B G : ℕ → Set Ω)
    (hB : ∀ p < J, μ (A ∩ B p) ≤
      ENNReal.ofReal ((((l : ℝ) ^ 2) ^ 2 + (l : ℝ) ^ 2 + 7) * ((l : ℝ) ^ 2) ^ (-D)) * μ A)
    (hG : ∀ i < (5 : ℕ), CondFail l μ A (G i) D)
    (hsub : ∀ ω ∈ A, ω ∈ Bad → (∃ p < J, ω ∈ B p) ∨ ∃ i < (5 : ℕ), ω ∈ G i) :
    CondFail l μ A Bad 75 := by
  classical
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hV16 : 16 ≤ V := by rw [hV]; nlinarith
  have hV0 : 0 < V := by linarith
  have hV1 : 1 ≤ V := by linarith
  have hpow : ∀ x : ℝ, 0 ≤ V ^ x := fun x => Real.rpow_nonneg hV0.le x
  have hmono : ∀ {E : Set Ω} {x y : ℝ}, x ≤ y → CondFail l μ A E y → CondFail l μ A E x := by
    intro E x y hxy h
    unfold CondFail at h ⊢
    refine h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
  have hleg : ∀ p < J, CondFail l μ A (B p) (D - 3) := by
    intro p hp
    unfold CondFail
    have hc : (V ^ 2 + V + 7) * V ^ (-D) ≤ V ^ (-(D - 3)) := by
      have e : V ^ (-(D - 3)) = V ^ 3 * V ^ (-D) := by
        rw [show -(D - 3) = 3 + -D by ring, Real.rpow_add hV0]
        norm_cast
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (hpow _)
      nlinarith [mul_le_mul_of_nonneg_left hV16 (sq_nonneg V)]
    exact (hB p hp).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)
  set C : ℕ → Set Ω := fun k => if k < J then B k else G (k - J) with hC
  have hU := uniform_condFail_biUnion l μ A C (Finset.range (J + 5)) (D - 3) 75
    (fun k hk => by
      have hk5 : k < J + 5 := Finset.mem_range.1 hk
      simp only [hC]
      split_ifs with c0
      · exact hleg k c0
      · exact hmono (by linarith) (hG (k - J) (by omega))) (by
      rw [Finset.card_range]
      have hJV : ((J + 5 : ℕ) : ℝ) ≤ V ^ ((D - 3) - 75) := by
        have h2' : V ^ (2 : ℝ) ≤ V ^ ((D - 3) - 75) :=
          Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
        rw [Real.rpow_two] at h2'
        have hJ5 : (J : ℝ) + 5 ≤ V ^ 2 := by
          have h1 : (J : ℝ) + 5 ≤ V := by rw [hV]; nlinarith
          exact h1.trans (by nlinarith)
        push_cast
        linarith
      have e : V ^ (-(75 : ℝ)) = V ^ ((D - 3) - 75) * V ^ (-(D - 3)) := by
        rw [← Real.rpow_add hV0]
        ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right hJV (hpow _))
  refine uniform_condFail_mono l μ hU fun ω hωA hω => ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_range]
  rcases hsub ω hωA hω with ⟨p, hp, h⟩ | ⟨i, hi, h⟩
  · exact ⟨p, by omega, by simp only [hC, hp, ite_true]; exact h⟩
  · refine ⟨J + i, by omega, ?_⟩
    simp only [hC, show ¬ J + i < J by omega, ite_false, Nat.add_sub_cancel_left]
    exact h

/-- A state with (9.2) of error `1/4` around `m`, `Im m ≥ 1`, at a scale `ρℓ ≤ L`, has its
potential in the domain of the root (§9.1.2). -/
theorem ordLegs_root {l : ℕ} [NeZero l] (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ)
    (p : (Site l → ℝ) × ℝ) {m : ℂ} {ρ : ℝ} (hm : 1 ≤ m.im)
    (hρ : ρ * ellOf (stateData' H0 E γ p) ≤ l) (h : EmpErr (stateData' H0 E γ p) m ρ (1 / 4)) :
    p ∈ rootDomain' H0 E γ := by
  classical
  by_contra hn
  have hν : (stateData' H0 E γ p).ν = 0 := by
    change rootField' H0 E γ p = 0
    unfold rootField'
    rw [dite_eq_right hn]
  have h' := h 0 0 l hρ
  have huniv : sqrW (0 : ZMod l) 0 l = Finset.univ := by
    unfold sqrW
    exact Finset.filter_true_of_mem fun a _ => ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hsum : ∑ a ∈ sqrW (0 : ZMod l) 0 l, ‖(stateData' H0 E γ p).ν a - m‖ ^ 2 =
      ((l : ℝ) * ‖m‖) ^ 2 := by
    rw [huniv, hν]
    simp only [Pi.zero_apply, zero_sub, norm_neg, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum, Real.sqrt_sq (by positivity)] at h'
  have h1 : 1 ≤ ‖m‖ := hm.trans ((le_abs_self _).trans (Complex.abs_im_le_norm m))
  have h2 := mul_le_mul_of_nonneg_left h1 hl0.le
  linarith only [h', h2, hl0]

/-- The envelope row of the exit: at `p = pVol ≥ 2048C² + 100`, `0 ≤ Δ ≤ p/100`,
`γ ≤ (C + 1)^{−2}` and `i ≤ p/50`, the envelope of a restart is at most `L²/4 = e^{p−1}/4`. -/
theorem ordLegs_env_row {CX P Δ γ i : ℝ} (hCX : 0 < CX) (hP : 2048 * CX ^ 2 + 100 ≤ P)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ P / 100) (hγ : γ ≤ 1 / (CX + 1) ^ 2)
    (hi : i ≤ P / 50) :
    2 * Real.exp (i + CX * (Real.sqrt (1 + Δ) + Δ * Real.sqrt γ) +
      CX * (1 + Real.log (2 + Δ))) ≤ Real.exp (P - 1) / 4 := by
  have hP100 : 100 ≤ P := by nlinarith only [hP, sq_nonneg CX]
  have hP0 : 0 ≤ P := by linarith only [hP100]
  set s := Real.sqrt (2 + P) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 + P := Real.sq_sqrt (by linarith only [hP0])
  have hs1 : 1 ≤ s := by nlinarith only [hs0, hs2, hP0]
  have h1 : Real.sqrt (1 + Δ) ≤ s := Real.sqrt_le_sqrt (by linarith only [hΔ, hP0])
  have h2 : Real.log (2 + Δ) ≤ 2 * s := by
    have ha : Real.log (2 + Δ) ≤ Real.log (2 + P) :=
      Real.log_le_log (by linarith only [hΔ0]) (by linarith only [hΔ, hP0])
    have hb := Real.log_le_sub_one_of_pos (x := s) (by linarith only [hs1])
    have hc : Real.log s = Real.log (2 + P) / 2 := Real.log_sqrt (by linarith only [hP0])
    linarith only [ha, hb, hc]
  have h3 : 32 * CX * s ≤ P := by
    have h : (32 * CX * s) ^ 2 ≤ P ^ 2 := by
      have e : (32 * CX * s) ^ 2 = 1024 * CX ^ 2 * (2 + P) := by rw [← hs2]; ring
      have h' : 1024 * CX ^ 2 ≤ P / 2 - 50 := by linarith only [hP]
      have := mul_le_mul_of_nonneg_right h' (by linarith only [hP0] : (0 : ℝ) ≤ 2 + P)
      nlinarith only [e, this, hP100]
    nlinarith only [h, hP0, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hCX.le) hs0]
  have h4 : Real.sqrt γ ≤ 1 / (CX + 1) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow]
  have h5 : CX * (Δ * Real.sqrt γ) ≤ P / 100 := by
    have ha : Δ * Real.sqrt γ ≤ P / 100 * (1 / (CX + 1)) :=
      mul_le_mul hΔ h4 (Real.sqrt_nonneg _) (by linarith only [hP0])
    have hb : CX * (1 / (CX + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith only
    calc CX * (Δ * Real.sqrt γ) ≤ CX * (P / 100 * (1 / (CX + 1))) :=
          mul_le_mul_of_nonneg_left ha hCX.le
      _ = P / 100 * (CX * (1 / (CX + 1))) := by ring
      _ ≤ P / 100 * 1 := mul_le_mul_of_nonneg_left hb (by linarith only [hP0])
      _ = P / 100 := mul_one _
  have h6 : CX * (Real.sqrt (1 + Δ) + (1 + Real.log (2 + Δ))) ≤ CX * (4 * s) :=
    mul_le_mul_of_nonneg_left (by linarith only [h1, h2, hs1]) hCX.le
  have hexp : i + CX * (Real.sqrt (1 + Δ) + Δ * Real.sqrt γ) + CX * (1 + Real.log (2 + Δ)) ≤
      P / 5 := by
    nlinarith only [h3, h5, h6, hi, hP0]
  have h8 : (8 : ℝ) ≤ Real.exp (P - 1 - P / 5) := by
    have := Real.add_one_le_exp (P - 1 - P / 5)
    linarith only [this, hP100]
  have h9 : Real.exp (P - 1) = Real.exp (P - 1 - P / 5) * Real.exp (P / 5) := by
    rw [← Real.exp_add]
    ring_nf
  have h10 := mul_le_mul_of_nonneg_right h8 (Real.exp_pos (P / 5)).le
  have h11 := Real.exp_le_exp.2 hexp
  linarith only [h9, h10, h11]

end Aux

/-! ### Measurability of the exit events -/

section ExitMeas

variable {l : ℕ} [NeZero l]

/-- The gap `‖Q‖ ≤ t` and the upper bounds of the cell masses on every grid are a measurable event
at a measurable family of states. -/
theorem ordLegs_bounds_meas {Ω : Type*} [MeasurableSpace Ω]
    {Gf : Ω → Matrix (Site l) (Site l) ℂ} {ν : Ω → Site l → ℂ} (hG : Measurable Gf)
    (hν : Measurable ν) (m₀ β₀ κm κp ℓ mhi t : ℝ) :
    MeasurableSet {ω | OpNormLe (analyticQ (Gf ω) β₀) t ∧
      ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ →
        ∀ I, G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ≤ mhi} := by
  have hGe : ∀ a b, Measurable fun ω => Gf ω a b := fun a b => hG.eval_matrix
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · refine uniform_meas_forall
      (fun ω (x : Site l → ℂ) => ∑ a, ‖(analyticQ (Gf ω) β₀ *ᵥ x) a‖ ^ 2)
      (fun _ x => t ^ 2 * ∑ a, ‖x a‖ ^ 2) (fun x => ?_) (fun _ => measurable_const)
      (fun ω => ?_) (fun _ => by fun_prop)
    · simp only [Matrix.mulVec, dotProduct, analyticQ, Matrix.of_apply]
      fun_prop
    · simp only [Matrix.mulVec, dotProduct]
      fun_prop
  · have := ordLegs_cellGrid_countable (l := l)
    have hmass : Measurable fun ω => (uniform_dat m₀ β₀ Gf ν ω).mass :=
      uniform_mass_meas m₀ β₀ (G := Gf) hν
    have e : {ω | ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ →
        ∀ I, G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ≤ mhi} =
        ⋂ G' : Spatial.CellGrid l, {ω | G'.Comparable κm κp ℓ →
          ∀ I, G'.cellMass (uniform_dat m₀ β₀ Gf ν ω).mass I ≤ mhi} := by
      ext ω
      simp
    rw [e]
    refine MeasurableSet.iInter fun G' => ordLegs_imp_meas fun _ => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun I =>
      measurableSet_le (ordLegs_cellMass_meas G' hmass I) measurable_const

/-- The bound `|ν| + 1/y ≤ v` at every site is a measurable event. -/
theorem ordLegs_field_meas {Ω : Type*} [MeasurableSpace Ω]
    {Gf : Ω → Matrix (Site l) (Site l) ℂ} {ν : Ω → Site l → ℂ} (hν : Measurable ν)
    (m₀ β₀ v : ℝ) :
    MeasurableSet {ω | ∀ a, ‖(uniform_dat m₀ β₀ Gf ν ω).ν a‖ +
      1 / (uniform_dat m₀ β₀ Gf ν ω).y a ≤ v} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => measurableSet_le ?_ measurable_const
  have hy := uniform_y_meas m₀ β₀ (G := Gf) hν a
  change Measurable fun ω => ‖ν ω a‖ + 1 / (uniform_dat m₀ β₀ Gf ν ω).y a
  exact (by fun_prop : Measurable fun ω => ‖ν ω a‖).add (measurable_const.div hy)

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The tracked bounds of the exit of leg `p` at its node `j` are an event of the past at
`ret p + j`. -/
theorem ordLegs_exit_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar) (aH Ng N0 AF D : ℝ)
    (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D) (p j : ℕ) (κm κp ℓ mhi v : ℝ)
    (Trk : GridSpace (Site l) n Ωs → Prop)
    (hTrk : MeasurableSet[gridPast (R.ret p + j)] {ω | Trk ω}) :
    MeasurableSet[gridPast (R.ret p + j)] {ω |
      (((R.leg p).st ω j).1 = true →
        OpNormLe (analyticQ ((R.leg p).dat ω j).G ((R.leg p).dat ω j).β) (3 / 32) ∧
          ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ →
            ∀ I, G'.cellMass ((R.leg p).dat ω j).mass I ≤ mhi) ∧
      (((R.leg p).st ω j).1 = true →
        ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω (R.ret p + j) →
        Trk ω ∧ ∀ a, ‖((R.leg p).dat ω j).ν a‖ + 1 / ((R.leg p).dat ω j).y a ≤ v)} := by
  have hk : (R.leg p).k₀ = R.ret p := hR.2.1 p
  have hal := uniform_flag_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hag := unifLegGood_aliveGuard_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hG := ordLegs_datG_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  have hν := uniform_datν_meas (R.leg p) gp aH Ng N0 AF D (hH p) j
  rw [hk] at hal hag hG hν
  have h1 := @ordLegs_bounds_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret p + j))
    (fun ω => ((R.leg p).dat ω j).G) (fun ω => ((R.leg p).dat ω j).ν) hG hν
    (1 / (R.leg p).γ) (remVar (R.leg p).γ ((R.leg p).t j)) κm κp ℓ mhi (3 / 32)
  have h2 := @ordLegs_field_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret p + j))
    (fun ω => ((R.leg p).dat ω j).G) (fun ω => ((R.leg p).dat ω j).ν) hν
    (1 / (R.leg p).γ) (remVar (R.leg p).γ ((R.leg p).t j)) v
  have e : {ω : GridSpace (Site l) n Ωs |
      (((R.leg p).st ω j).1 = true →
        OpNormLe (analyticQ ((R.leg p).dat ω j).G ((R.leg p).dat ω j).β) (3 / 32) ∧
          ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ →
            ∀ I, G'.cellMass ((R.leg p).dat ω j).mass I ≤ mhi) ∧
      (((R.leg p).st ω j).1 = true →
        ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω (R.ret p + j) →
        Trk ω ∧ ∀ a, ‖((R.leg p).dat ω j).ν a‖ + 1 / ((R.leg p).dat ω j).y a ≤ v)} =
      ({ω | ((R.leg p).st ω j).1 = true}ᶜ ∪
        {ω | OpNormLe (analyticQ ((R.leg p).dat ω j).G ((R.leg p).dat ω j).β) (3 / 32) ∧
          ∀ G' : Spatial.CellGrid l, G'.Comparable κm κp ℓ →
            ∀ I, G'.cellMass ((R.leg p).dat ω j).mass I ≤ mhi}) ∩
      ({ω | ((R.leg p).st ω j).1 = true ∧
          ((R.leg p).st ω j).2 ∈ (R.leg p).guard ω (R.ret p + j)}ᶜ ∪
        ({ω | Trk ω} ∩
          {ω | ∀ a, ‖((R.leg p).dat ω j).ν a‖ + 1 / ((R.leg p).dat ω j).y a ≤ v})) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq,
      imp_iff_not_or, not_and_or, or_assoc]
  rw [e]
  exact (hal.compl.union h1).inter (hag.compl.union (hTrk.inter h2))

/-- The failure of the common event of §18.2 [re:uniform] at the incoming trace of a return
`i ≥ 1`, apart from (9.2) and the singleton source bounds, is an event of the past at `ret i`. -/
theorem ordLegs_forbidden_meas (R : LegRun l n Ωs) (hR : R.OK) (gp : GuardPar)
    (aH Ng N0 AF D : ℝ) (hH : ∀ i, RunHyps (R.leg i) gp aH Ng N0 AF D)
    (cg : ℕ → Spatial.CellGrid l) (T : ℕ → ℝ) (αret q Hn An : ℝ) (m' : ℕ) (S : ℕ → ℝ) (m : ℂ)
    (ρ₀ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    MeasurableSet[gridPast (R.ret i)] {ω | ¬ UnifGood (R.datAt ω (i - 1) (R.ret i)) (cg i)
      (R.nc (i - 1)) (fun c => R.comp (i - 1) c ω) αret (T i) q Hn An (4 * m') (m' + 10) S m ρ₀
      (1 / 4)} := by
  have hle : R.ret (i - 1) ≤ R.ret i := hR.1.monotone (Nat.sub_le i 1)
  have hG := ord_datG_meas R hR gp aH Ng N0 AF D hH hle
  have hν := uniform_datAt_meas R hR gp aH Ng N0 AF D hH hle
  have hΔ : ∀ c, Measurable[gridPast (R.ret i)] fun ω => R.comp (i - 1) c ω := fun c => by
    have := (hR.2.2.2.1 (i - 1) c).1
    rwa [Nat.sub_add_cancel hi] at this
  obtain ⟨r, hr⟩ : ∃ r, r = R.leg (i - 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = R.ret i - R.ret (i - 1) := ⟨_, rfl⟩
  have hU := @uniform_unifGood_meas l _ (GridSpace (Site l) n Ωs) (gridPast (R.ret i))
    (1 / r.γ) (remVar r.γ (r.t j)) (fun ω => (R.datAt ω (i - 1) (R.ret i)).G)
    (fun ω => (R.datAt ω (i - 1) (R.ret i)).ν) hG hν
    (fun c ω => R.comp (i - 1) c ω) hΔ (cg i) (R.nc (i - 1)) αret (T i) q Hn An (4 * m')
    (m' + 10) S m ρ₀ (1 / 4)
  subst hr hj
  exact hU.compl

end ExitMeas

end Anderson2D.Trans

end

end
