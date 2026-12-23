module

public import Anderson2D.Assign.Prefix
public import Anderson2D.HostWarm.Resid
public import Anderson2D.HostWarm.HostPoint
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Tools for the simultaneous assignment

The histories of a square as a measurable space, the measurability of the blocks of the
installation table, and mixtures of independent coordinates, §§27.2 and 27.3.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Return
open Anderson2D.Stage Anderson2D.PathWarm Anderson2D.Lists Anderson2D.Regrade Anderson2D.RLists

noncomputable section

namespace Anderson2D.Assign

variable {n l : ℕ} [NeZero l] {κ : Type}

/-! ### Histories -/

/-- The metrics and the blocks of one square at one join. -/
abbrev Run_Bk (l : ℕ) (κ : Type) : Type :=
  κ → Matrix (Site l) (Site l) ℝ × Matrix (Site l) (Site l) ℝ

/-- The history of one square: the metrics and blocks at the joins, and the draws. -/
abbrev Run_HS (l n : ℕ) (κ : Type) : Type := (ℕ → Run_Bk l κ) × (Fin n → Site l → ℝ)

/-- The history with given cells. -/
def run_hist (cell : ℕ → Site l → κ) (h : Run_HS l n κ) : Hist l n κ :=
  ⟨⟨cell, fun j _ i => (h.1 j i).1, fun j _ i => (h.1 j i).2⟩, h.2⟩

/-- The state before the join `j` reads the blocks at the earlier joins and the draws before the
join. -/
theorem run_pre_congr {F : Fr n} (hk : StrictMono F.k) {h h' : Hist l n κ} {j : ℕ}
    (hc : ∀ i < j, h.c.cell i = h'.c.cell i) (hV : ∀ i < j, h.c.V i () = h'.c.V i ())
    (hΦ : ∀ i < j, h.c.Φ i () = h'.c.Φ i ())
    (hG : ∀ i : Fin n, (i : ℕ) < F.k j → h.G i = h'.G i) : h.pre F j = h'.pre F j := by
  let h₁ : Hist l n κ := ⟨⟨fun i => if i < j then h.c.cell i else h'.c.cell i,
    fun i _ => if i < j then h.c.V i () else h'.c.V i (),
    fun i _ => if i < j then h.c.Φ i () else h'.c.Φ i ()⟩, h.G⟩
  have e1 : h.pre F j = h₁.pre F j := by
    refine prop_asm_preE_congr _ _ _ _ _ _ F.k fun i hi => ?_
    simp only [stageCorrE', Hist.lift, h₁, hi, ite_true]
  have e2 : h₁ = ⟨h'.c, h.G⟩ := by
    have a1 : (fun i => if i < j then h.c.cell i else h'.c.cell i) = h'.c.cell :=
      funext fun i => by split_ifs with hi; exacts [hc i hi, rfl]
    have a2 : (fun i (_ : Unit) => if i < j then h.c.V i () else h'.c.V i ()) = h'.c.V :=
      funext fun i => funext fun _ => by split_ifs with hi; exacts [hV i hi, rfl]
    have a3 : (fun i (_ : Unit) => if i < j then h.c.Φ i () else h'.c.Φ i ()) = h'.c.Φ :=
      funext fun i => funext fun _ => by split_ifs with hi; exacts [hΦ i hi, rfl]
    simp only [h₁, a1, a2, a3]
  rw [e1, e2]
  have h3 := (hist_past (F := { F with N := j }) hk (h := ⟨h'.c, h.G⟩) (h' := h')
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hG⟩).1 j le_rfl
  exact h3

/-- The state before a join is measurable in the history. -/
theorem run_pre_meas (F : Fr n) (hk : StrictMono F.k) (cell : ℕ → Site l → κ) (j : ℕ) :
    Measurable (fun h : Run_HS l n κ => ((run_hist cell h).pre F j).G) ∧
    Measurable fun h : Run_HS l n κ => ((run_hist cell h).pre F j).ν := by
  let Ωs : Fin (n + 1) → Type := fun _ => ℕ → Run_Bk l κ
  let c : StageCorr' l (GridSpace (Site l) n Ωs) κ :=
    ⟨cell, fun j ω i => (ω.1 0 j i).1, fun j ω i => (ω.1 0 j i).2⟩
  have hs : ∀ m, Measurable[gridPast m] fun ω : GridSpace (Site l) n Ωs => ω.1 0 := fun m =>
    Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le 0 (Nat.zero_le _) le_rfl))
  have hΦ : ∀ j i, Measurable[gridPast (F.k j)] fun ω => c.Φ j ω i := fun j i =>
    (measurable_snd.comp ((measurable_pi_apply (X := fun _ : κ => Matrix (Site l) (Site l) ℝ ×
      Matrix (Site l) (Site l) ℝ) i).comp (measurable_pi_apply (X := fun _ : ℕ => Run_Bk l κ)
        j))).comp (hs _)
  have hV : ∀ j i, Measurable[gridPast (F.k j)] fun ω => c.V j ω i := fun j i =>
    (measurable_fst.comp ((measurable_pi_apply (X := fun _ : κ => Matrix (Site l) (Site l) ℝ ×
      Matrix (Site l) (Site l) ℝ) i).comp (measurable_pi_apply (X := fun _ : ℕ => Run_Bk l κ)
        j))).comp (hs _)
  have h1 := (stagePre_measurable F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g
    (oneCell (stageCorrE' c)) F.k hk.monotone
    (fun j _ => stageCorrE'_measurable F.k c hΦ hV j) (fun _ _ => measurable_const) j).2
  have h2 : ∀ ω : GridSpace (Site l) n Ωs, (histOf c ω).pre F j =
      stagePre F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (oneCell (stageCorrE' c)) F.k ω j :=
    fun ω => ((hist_eval F c ω).1 j).trans
      (stagePreE_oneCell _ _ _ _ _ _ _ _ (fun j ω => stageCorrE'_isSymm c j ω) ω j)
  let e : Run_HS l n κ → GridSpace (Site l) n Ωs := fun h => (fun _ => h.1, h.2, 0)
  have h3 : Measurable e := (Measurable.of_eval fun _ => measurable_fst).prodMk
    (measurable_snd.prodMk measurable_const)
  have h4 : ∀ h, (run_hist cell h).pre F j =
      stagePre F.E F.𝔪 F.𝔟 (((l : ℝ) ^ 2) ^ (-F.aρ)) F.m F.g (oneCell (stageCorrE' c)) F.k
        (e h) j := fun h => h2 (e h)
  simp only [h4]
  exact ⟨(h1.1.mono (gridPast_le _) le_rfl).comp h3, (h1.2.mono (gridPast_le _) le_rfl).comp h3⟩

/-! ### Functions of a matrix -/

section Cfc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A pointwise limit of continuous functions acts on real matrices as a Borel map. -/
private theorem run_cfc_lim {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} (hg : ∀ i, Measurable fun V :
    Matrix ι ι ℝ => cfc (g i) V) (hlim : ∀ t, Filter.Tendsto (g · t) Filter.atTop (nhds (f t))) :
    Measurable fun V : Matrix ι ι ℝ => cfc f V := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (ι → ι → ℝ))
  refine measurable_of_tendsto_metrizable hg (tendsto_pi_nhds.2 fun V => ?_)
  by_cases hV : V.IsHermitian
  · have e : ∀ g : ℝ → ℝ, cfc g V = (hV.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun i => g (hV.eigenvalues i)) * star (hV.eigenvectorUnitary : Matrix ι ι ℝ) :=
      fun g => by
        rw [hV.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
        rfl
    simp only [e]
    have hc : Continuous fun D : ι → ℝ => (hV.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal D * star (hV.eigenvectorUnitary : Matrix ι ι ℝ) :=
      (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
    exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun i => hlim _)
  · have h0 : ∀ g : ℝ → ℝ, cfc g V = 0 := fun g => cfc_apply_of_not_predicate V hV
    simp only [h0]
    exact tendsto_const_nhds

/-- The functional calculus of a continuous function on real matrices is Borel. -/
theorem run_cfc_meas {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable fun V : Matrix ι ι ℝ => cfc f V := by
  obtain ⟨p, hp⟩ := tsEventMeas_poly_approx hf
  have hH : MeasurableSet {V : Matrix ι ι ℝ | V.IsHermitian} :=
    (isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id).measurableSet
  refine run_cfc_lim (g := fun k t => (p k).eval t) (fun k => ?_) hp
  have h : (fun V : Matrix ι ι ℝ => cfc (fun t => (p k).eval t) V) =
      fun V => if V.IsHermitian then Polynomial.aeval V (p k) else 0 := by
    funext V
    split_ifs with hV
    · exact cfc_polynomial (p k) V hV
    · exact cfc_apply_of_not_predicate V hV
  rw [h]
  exact Measurable.ite hH (Polynomial.continuous_aeval _).measurable measurable_const

/-- The cutoff is a Borel function of the matrix. -/
private theorem run_cutoff_meas (δ : ℝ) :
    Measurable fun S : Matrix ι ι ℝ => CommonJump.cutoff δ S := by
  refine run_cfc_lim (g := fun k t => t * max 0 (min 1 (1 - k * (|t| - δ))))
    (fun k => run_cfc_meas (by fun_prop)) fun t => ?_
  by_cases ht : |t| ≤ δ
  · simp only [ht, ite_true]
    refine tendsto_const_nhds.congr fun k => ?_
    have h1 : (k : ℝ) * (|t| - δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (by linarith)
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · simp only [ht, ite_false]
    have hpos : 0 < |t| - δ := by linarith [not_le.1 ht]
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (|t| - δ))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with k hk
    have h1 : 1 ≤ (k : ℝ) * (|t| - δ) := by
      rw [← div_le_iff₀ hpos]
      exact hN.trans (by exact_mod_cast hk)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

/-- The cutoff part of a displacement is a Borel function of the metric and the displacement. -/
theorem run_phi_meas (δ : ℝ) :
    Measurable fun p : Matrix ι ι ℝ × (ι → ℝ) => phi p.1 δ p.2 := by
  refine (run_cutoff_meas δ).comp ?_
  unfold scaled
  have h1 : Measurable fun p : Matrix ι ι ℝ × (ι → ℝ) => cfc Real.sqrt p.1 :=
    (run_cfc_meas Real.continuous_sqrt).comp measurable_fst
  have h2 : Measurable fun p : Matrix ι ι ℝ × (ι → ℝ) => (diagonal p.2 : Matrix ι ι ℝ) :=
    (continuous_id.matrix_diagonal).measurable.comp measurable_snd
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun i _ => (Finset.measurable_sum _ fun m _ =>
    h1.eval_matrix.mul h2.eval_matrix).mul h1.eval_matrix

/-- The cutoff part of a measurable displacement in a measurable metric is measurable. -/
theorem run_phi_meas' {Ω : Type*} [MeasurableSpace Ω] (δ : ℝ) {V : Ω → Matrix ι ι ℝ}
    (hV : Measurable V) {v : Ω → ι → ℝ} (hv : Measurable v) :
    Measurable fun ω => phi (V ω) δ (v ω) := by
  have hh : Measurable fun ω => (V ω, v ω) := hV.prodMk hv
  have h2 := (run_phi_meas δ).comp hh
  exact h2

end Cfc

omit [NeZero l] in
/-- The restriction to a cell is measurable. -/
theorem run_block_meas (cell : Site l → κ) (q : κ) :
    Measurable (cellBlock cell q) := by
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [cellBlock, of_apply]
  split_ifs
  · exact measurable_id.eval_matrix
  · exact measurable_const

/-- A function of the block of a cell that vanishes at `0` is supported on the cell. -/
private theorem run_cfc_supp (cell : Site l → κ) (q : κ) (X : Matrix (Site l) (Site l) ℝ)
    {f : ℝ → ℝ} (hf : f 0 = 0) {x z : Site l} (h : cfc f (cellBlock cell q X) x z ≠ 0) :
    cell x = q ∧ cell z = q := by
  classical
  rw [resid_cellBlock_eq, resid_cfc_conj _ (resid_emb_isometry Subtype.val_injective) f hf] at h
  by_contra hc
  refine h (resid_emb_zero _ ?_)
  rw [not_and_or] at hc
  exact hc.imp (fun h i hi => h (hi ▸ i.2)) fun h i hi => h (hi ▸ i.2)

/-- The cutoff part in the metric of a cell is supported on the cell. -/
theorem run_phi_supp (cell : Site l → κ) (q : κ) (V : Matrix (Site l) (Site l) ℝ) (δ : ℝ)
    (v : Site l → ℝ) {x z : Site l} (h : phi (cellBlock cell q V) δ v x z ≠ 0) :
    cell x = q ∧ cell z = q := by
  have hS : cellBlock cell q (scaled (cellBlock cell q V) v) = scaled (cellBlock cell q V) v := by
    refine resid_cellBlock_self fun x z h => ?_
    unfold scaled at h
    rw [Matrix.mul_apply] at h
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mul_diagonal] at hy
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hy)
    exact ⟨(run_cfc_supp cell q V Real.sqrt_zero h1).1,
      (run_cfc_supp cell q V Real.sqrt_zero (right_ne_zero_of_mul hy)).2⟩
  unfold phi CommonJump.cutoff at h
  rw [← hS] at h
  exact run_cfc_supp cell q _ (by simp) h

/-- The own metric is supported on the cell. -/
theorem run_ownV_supp (d : RespData l) (cell : Site l → κ) (q : κ) {x z : Site l}
    (h : ownV d cell q x z ≠ 0) : cell x = q ∧ cell z = q := by
  simp only [ownV, cellMetric, of_apply, Fintype.sum_unique] at h
  have h1 : cellZ d cell q x z ≠ 0 := fun h0 => h (by rw [h0, zero_div])
  have h0 : (fun t : ℝ => t ^ (3 / 4 : ℝ)) 0 = 0 := Real.zero_rpow (by norm_num)
  exact run_cfc_supp cell q _ h0 h1

/-- The own metric is measurable in the state. -/
private theorem run_ownV_meas' {Ω' : Type*} [MeasurableSpace Ω'] {d : Ω' → RespData l}
    {β₀ : ℝ} (hβ : ∀ ω, (d ω).β = β₀) (hG : Measurable fun ω => (d ω).G)
    (hν : Measurable fun ω => (d ω).ν) (cell : Site l → κ) (q : κ) :
    Measurable fun ω => ownV (d ω) cell q := by
  have hyv : ∀ a, Measurable fun ω => (d ω).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hC : Measurable fun ω => (d ω).C := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [RespData.C, of_apply, hβ]
    exact ((measurable_const.mul (Complex.measurable_ofReal.comp (hyv a).sqrt)).mul
      hG.eval_matrix).mul (Complex.measurable_ofReal.comp (hyv b).sqrt)
  have hL : Measurable fun ω => realL (d ω) := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [realL, of_apply]
    exact Complex.measurable_re.comp (tsEvent_meas_inv hC).eval_matrix
  have hD : Measurable fun ω => dpow 0.98 (realL (d ω)) := by
    refine (run_cfc_meas (f := fun t : ℝ => (1 + t ^ 2) ^ (-0.98 / 2 : ℝ)) ?_).comp hL
    exact Continuous.rpow_const (by fun_prop) fun t => Or.inl (by positivity)
  have hZ : Measurable fun ω => cellZ (d ω) cell q :=
    (run_cfc_meas (Real.continuous_rpow_const (q := 3 / 4) (by norm_num))).comp
      ((run_block_meas cell q).comp hD)
  refine Measurable.of_eval_matrix _ fun a b => ?_
  simp only [ownV, cellMetric, of_apply, Fintype.sum_unique, hβ]
  exact hZ.eval_matrix.div (((hyv a).const_mul _).sqrt.mul ((hyv b).const_mul _).sqrt)

/-- The own metric before a join is measurable in the history. -/
theorem run_ownV_meas (F : Fr n) (hk : StrictMono F.k) (cell : ℕ → Site l → κ) (j : ℕ)
    (cell' : Site l → κ) (q : κ) :
    Measurable fun h : Run_HS l n κ => ownV ((run_hist cell h).pre F j) cell' q :=
  run_ownV_meas' (β₀ := F.bet j) (fun _ => rfl) (run_pre_meas F hk cell j).1
    (run_pre_meas F hk cell j).2 cell' q

/-- The blocks allowed at the join `j` after the history `h`. -/
def run_allowed (F : Fr n) (cell : ℕ → Site l → κ) (j : ℕ) (h : Run_HS l n κ)
    (e : Run_Bk l κ) : Prop :=
  ∀ i, SymOpLe (e i).2 F.dl ∧ cellBlock (cell j) i (e i).2 = (e i).2 ∧
    OwnCopyLe (cellBlock (cell j) i (e i).1) (cellZ ((run_hist cell h).pre F j) (cell j) i)
      (fun x => Real.sqrt (((run_hist cell h).pre F j).β * ((run_hist cell h).pre F j).y x))

/-- The set of allowed blocks is measurable in the history and the blocks. -/
theorem run_allowed_meas [Finite κ] (F : Fr n) (hk : StrictMono F.k) (cell : ℕ → Site l → κ)
    (j : ℕ) : MeasurableSet {p : Run_HS l n κ × Run_Bk l κ | run_allowed F cell j p.1 p.2} := by
  have : Countable κ := Finite.to_countable
  have h2 : ∀ i, Measurable fun p : Run_HS l n κ × Run_Bk l κ => (p.2 i).2 := fun i =>
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  have h1 : ∀ i, Measurable fun p : Run_HS l n κ × Run_Bk l κ => (p.2 i).1 := fun i =>
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have c1 : IsClosed {Φ : Matrix (Site l) (Site l) ℝ | SymOpLe Φ F.dl} := by
    unfold SymOpLe
    rw [Set.ofPred_and]
    refine IsClosed.inter (isClosed_eq (f := fun Φ : Matrix (Site l) (Site l) ℝ => Φᵀ)
      continuous_id.matrix_transpose continuous_id) ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
    fun_prop
  have c2 : IsClosed {V : Matrix (Site l) (Site l) ℝ | V.PosSemidef} := by
    have h : {V : Matrix (Site l) (Site l) ℝ | V.PosSemidef} =
        {V | V.IsHermitian} ∩ ⋂ x : Site l → ℝ, {V | 0 ≤ star x ⬝ᵥ (V *ᵥ x)} := by
      ext V
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact posSemidef_iff_dotProduct_mulVec
    rw [h]
    refine IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id) ?_
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    fun_prop
  simp only [run_allowed, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.ofPred_and, Set.ofPred_and]
  refine MeasurableSet.inter (h2 i c1.measurableSet) (MeasurableSet.inter ?_ ?_)
  · have hc : Continuous fun Φ : Matrix (Site l) (Site l) ℝ => cellBlock (cell j) i Φ := by
      refine continuous_matrix fun a b => ?_
      simp only [cellBlock, of_apply]
      split_ifs
      · exact continuous_id.matrix_elem a b
      · exact continuous_const
    exact h2 i (isClosed_eq hc continuous_id).measurableSet
  · have hm : Measurable fun p : Run_HS l n κ × Run_Bk l κ => cellBlock (cell j) i (p.2 i).1 -
        ownV ((run_hist cell p.1).pre F j) (cell j) i := by
      refine Measurable.of_eval_matrix _ fun a b => ?_
      exact ((run_block_meas _ _).comp (h1 i)).eval_matrix.sub
        ((run_ownV_meas F hk cell j _ i).comp measurable_fst).eval_matrix
    exact hm c2.measurableSet

/-- The own metric without a block is allowed. -/
theorem run_allowed_own (F : Fr n) (cell : ℕ → Site l → κ) (j : ℕ)
    (h : Run_HS l n κ) :
    run_allowed F cell j h fun q => (ownV ((run_hist cell h).pre F j) (cell j) q, 0) := by
  intro i
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨isSymm_zero, fun v => ?_⟩
    simp only [Matrix.zero_mulVec, Pi.zero_apply]
    have : 0 ≤ F.dl ^ 2 * ∑ x, v x ^ 2 := by positivity
    simpa using this
  · exact resid_cellBlock_self fun x z h => absurd rfl h
  · unfold OwnCopyLe
    dsimp only
    rw [resid_cellBlock_self fun x z h => run_ownV_supp _ _ _ h]
    change (ownV ((run_hist cell h).pre F j) (cell j) i -
      ownV ((run_hist cell h).pre F j) (cell j) i).PosSemidef
    rw [sub_self]
    exact PosSemidef.zero

/-! ### Independent coordinates -/

/-- The standard Gaussian law has mass one. -/
theorem run_std_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss
  infer_instance

/-- Two independent copies of a product law, mixed coordinate by coordinate, give the law. -/
theorem run_pi_mix {α : Type*} [Fintype α] {X : α → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : α → Prop) [DecidablePred p] :
    MeasurePreserving (fun q : (∀ i, X i) × (∀ i, X i) => fun i => if p i then q.1 i else q.2 i)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  have hm : Measurable fun q : (∀ i, X i) × (∀ i, X i) =>
      fun i => if p i then q.1 i else q.2 i := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : p i
    · simp only [hi, ite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [hi, ite_false]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun q : (∀ i, X i) × (∀ i, X i) => fun i => if p i then q.1 i else q.2 i) ⁻¹'
      Set.univ.pi s = (Set.univ.pi fun i => if p i then s i else Set.univ) ×ˢ
        (Set.univ.pi fun i => if p i then Set.univ else s i) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    rw [← forall_and]
    refine forall_congr' fun i => ?_
    by_cases hi : p i <;> simp [hi]
  rw [h1, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : p i <;> simp [hi]

/-- Replacing one coordinate by an independent one keeps a product law. -/
theorem run_pi_update {α : Type*} [Fintype α] [DecidableEq α] {X : α → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (s : α) : MeasurePreserving (fun q : (∀ i, X i) × X s => Function.update q.1 s q.2)
      ((Measure.pi μ).prod (μ s)) (Measure.pi μ) := by
  have h1 := run_pi_mix μ fun i => i ≠ s
  have h2 : MeasurePreserving (Prod.map id (Function.eval s))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (μ s)) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval μ s)
  have hm : Measurable fun q : (∀ i, X i) × X s => Function.update q.1 s q.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i = s
    · subst hi
      simpa using measurable_snd
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, ?_⟩
  rw [← h2.map_eq, Measure.map_map hm h2.measurable]
  refine Eq.trans ?_ h1.map_eq
  congr 1
  funext q i
  by_cases hi : i = s
  · subst hi
    simp
  · simp [hi]

/-- The law of a variable that reads an independent refreshed part through `Ψ`, on an event that
does not read this part. -/
theorem run_indep {Ω B α γ' : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace α]
    [MeasurableSpace γ'] {μ : Measure Ω} [IsFiniteMeasure μ] {β : Measure B}
    [IsProbabilityMeasure β] {Θ : Ω × B → Ω} (hΘ : MeasurePreserving Θ (μ.prod β) μ) {R : Set Ω}
    (hR : MeasurableSet R) (hRΘ : ∀ ω b, Θ (ω, b) ∈ R ↔ ω ∈ R) {X : Ω → α} (hX : Measurable X)
    {Z : Ω → γ'} (hZ : Measurable Z) {Ψ : α × B → γ'} (hΨ : Measurable Ψ)
    (h : ∀ ω b, Z (Θ (ω, b)) = Ψ (X ω, b)) :
    (μ.restrict R).map Z = (((μ.restrict R).map X).prod β).map Ψ := by
  have h1 : MeasurePreserving Θ ((μ.restrict R).prod β) (μ.restrict R) := by
    have h2 := hΘ.restrict_preimage hR
    have h3 : Θ ⁻¹' R = R ×ˢ Set.univ := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
      exact hRΘ q.1 q.2
    rw [h3, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    exact h2
  rw [← h1.map_eq, Measure.map_map hZ h1.measurable]
  have h4 : ((μ.restrict R).map X).prod β = ((μ.restrict R).prod β).map (Prod.map X id) := by
    rw [← Measure.map_prod_map _ _ hX measurable_id, Measure.map_id]
  rw [h1.map_eq, h4, Measure.map_map hΨ (hX.prodMap measurable_id)]
  congr 1
  funext q
  exact h q.1 q.2

/-- The part of a law on which a smaller law has positive density. -/
theorem run_dens {α : Type*} [MeasurableSpace α] (lam ν : Measure α) [IsFiniteMeasure lam]
    [IsFiniteMeasure ν] (h : lam ≪ ν) :
    ∃ G : Set α, MeasurableSet G ∧ lam Gᶜ = 0 ∧ ν.restrict G ≪ lam := by
  have hm := Measure.measurable_rnDeriv lam ν
  have hd := Measure.withDensity_rnDeriv_eq lam ν h
  have hG : MeasurableSet {x | lam.rnDeriv ν x ≠ 0} := hm (measurableSet_singleton 0).compl
  refine ⟨_, hG, ?_, ?_⟩
  · refine (congrFun (congrArg DFunLike.coe hd.symm) _).trans ?_
    rw [withDensity_apply _ hG.compl]
    refine (setLIntegral_congr_fun hG.compl fun x hx => not_not.1 hx).trans ?_
    simp
  · refine Measure.AbsolutelyContinuous.mk fun T hT h0 => ?_
    replace h0 := (congrFun (congrArg DFunLike.coe hd) T).trans h0
    rw [withDensity_apply _ hT, setLIntegral_eq_zero_iff hT hm] at h0
    rw [Measure.restrict_apply hT]
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h0)
    simp only [Set.mem_ofPred_eq, Classical.not_imp]
    exact ⟨hx.1, hx.2⟩

/-- A property that holds almost surely along a variable holds almost surely for its law, also
when the property is not measurable. -/
theorem run_ae_map {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace β]
    [StandardBorelSpace β] (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → β} (hX : Measurable X)
    {p : β → Prop} (h : ∀ᵐ ω ∂μ, p (X ω)) : ∀ᵐ x ∂μ.map X, p x := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · rw [Measure.eq_zero_of_isEmpty μ, Measure.map_zero, ae_zero]
    trivial
  obtain ⟨E, hE1, hE, hE0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ q ∂(μ.map X) ⊗ₘ condDistrib id X μ, q.2 ∉ E ∧ X q.2 = q.1 := by
    rw [compProd_map_condDistrib hX.aemeasurable aemeasurable_id]
    have hm : Measurable fun ω : Ω => (X ω, id ω) := hX.prodMk measurable_id
    have hs : MeasurableSet {q : β × Ω | q.2 ∉ E ∧ X q.2 = q.1} :=
      (measurable_snd hE.compl).inter
        (measurableSet_eq_fun (hX.comp measurable_snd) measurable_fst)
    refine (ae_map_iff hm.aemeasurable hs).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with ω hω
    exact ⟨hω, rfl⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with x hx
  obtain ⟨ω, hω, rfl⟩ := hx.exists
  exact not_not.1 fun hp => hω (hE1 hp)

/-- Independent families over two index sets give an independent family over the disjoint union. -/
private theorem run_sum_law {A B : Type*} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((Measure.infinitePi fun _ : A => μ).prod (Measure.infinitePi fun _ : B => μ)).map
      (fun q => (Sum.elim q.1 q.2 : A ⊕ B → ℝ)) = Measure.infinitePi fun _ : A ⊕ B => μ := by
  classical
  have hm : Measurable fun q : (A → ℝ) × (B → ℝ) => (Sum.elim q.1 q.2 : A ⊕ B → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with a | b
    · exact (measurable_pi_apply a).comp measurable_fst
    · exact (measurable_pi_apply b).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun _ _ => ht _)]
  have h1 : (fun q : (A → ℝ) × (B → ℝ) => (Sum.elim q.1 q.2 : A ⊕ B → ℝ)) ⁻¹' Set.pi s t =
      (Set.pi s.toLeft fun a => t (Sum.inl a)) ×ˢ (Set.pi s.toRight fun b => t (Sum.inr b)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_toLeft,
      Finset.mem_toRight]
    exact ⟨fun h => ⟨fun a ha => h _ ha, fun b hb => h _ hb⟩, fun h i hi => by
      rcases i with a | b
      exacts [h.1 a hi, h.2 b hi]⟩
  rw [h1, Measure.prod_prod, Measure.infinitePi_pi _ fun _ _ => ht _,
    Measure.infinitePi_pi _ fun _ _ => ht _]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]

/-- The native draw and the stream of retries of every position, read from an independent family
along an injective map of the indices. -/
theorem run_streams {Ω 𝕋 ι A : Type*} [MeasurableSpace Ω] [Fintype 𝕋] [Fintype ι]
    (P : Measure Ω) (X : Ω → A → ℝ)
    (hX : MeasurePreserving X P (Measure.infinitePi fun _ : A => gaussianReal 0 1))
    (σ : 𝕋 × (ι ⊕ ℕ × ι) → A) (hσ : Function.Injective σ) :
    MeasurePreserving (fun ω s => ((fun i => X ω (σ (s, Sum.inl i))),
        fun (m : ℕ) i => X ω (σ (s, Sum.inr (m, i))))) P
      (Measure.pi fun _ : 𝕋 => (stdGauss ι).prod (Measure.infinitePi fun _ : ℕ =>
        (Measure.pi fun _ : ι => gaussianReal 0 1))) := by
  have := run_std_prob ι
  have h1 : MeasurePreserving (fun (w : A → ℝ) i => w (σ i))
      (Measure.infinitePi fun _ : A => gaussianReal 0 1)
      (Measure.infinitePi fun _ : 𝕋 × (ι ⊕ ℕ × ι) => gaussianReal 0 1) :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj hσ⟩
  have h2 : MeasurePreserving (MeasurableEquiv.curry 𝕋 (ι ⊕ ℕ × ι) ℝ)
      (Measure.infinitePi fun _ : 𝕋 × (ι ⊕ ℕ × ι) => gaussianReal 0 1)
      (Measure.pi fun _ : 𝕋 => Measure.infinitePi fun _ : ι ⊕ ℕ × ι => gaussianReal 0 1) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry fun (_ : 𝕋) (_ : ι ⊕ ℕ × ι) => gaussianReal 0 1
  have h3 : MeasurePreserving (fun w : ι ⊕ ℕ × ι → ℝ => ((fun i => w (Sum.inl i)),
      fun (m : ℕ) i => w (Sum.inr (m, i))))
      (Measure.infinitePi fun _ : ι ⊕ ℕ × ι => gaussianReal 0 1)
      ((stdGauss ι).prod (Measure.infinitePi fun _ : ℕ =>
        (Measure.pi fun _ : ι => gaussianReal 0 1))) := by
    have hm : Measurable fun w : ι ⊕ ℕ × ι → ℝ => ((fun i => w (Sum.inl i)),
      fun (m : ℕ) i => w (Sum.inr (m, i))) := by fun_prop
    have hs : Measurable fun q : (ι → ℝ) × (ℕ × ι → ℝ) => (Sum.elim q.1 q.2 : ι ⊕ ℕ × ι → ℝ) := by
      refine measurable_pi_iff.2 fun i => ?_
      rcases i with a | b
      · exact (measurable_pi_apply a).comp measurable_fst
      · exact (measurable_pi_apply b).comp measurable_snd
    refine ⟨hm, ?_⟩
    rw [← run_sum_law, Measure.map_map hm hs]
    have e : (fun w : ι ⊕ ℕ × ι → ℝ => ((fun i => w (Sum.inl i)),
        fun (m : ℕ) i => w (Sum.inr (m, i)))) ∘
          (fun q : (ι → ℝ) × (ℕ × ι → ℝ) => (Sum.elim q.1 q.2 : ι ⊕ ℕ × ι → ℝ)) =
        Prod.map id (MeasurableEquiv.curry ℕ ι ℝ) := rfl
    rw [e, ← Measure.map_prod_map _ _ measurable_id (MeasurableEquiv.measurable _), Measure.map_id,
      Measure.infinitePi_map_curry fun (_ : ℕ) (_ : ι) => gaussianReal 0 1]
    simp only [Measure.infinitePi_eq_pi]
    rfl
  exact (measurePreserving_pi _ _ fun _ => h3).comp ((h2.comp h1).comp hX)

/-- The draws of the grid and the sequences of the seeds at the joins form an independent family. -/
theorem run_source {ι : Type*} [Fintype ι] {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]
    (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] {J : ℕ}
    (kk : Fin J → Fin (n + 1)) (hkk : Function.Injective kk)
    (S : ∀ j, Ωs (kk j) → ℕ → ℝ) (hSm : ∀ j, Measurable (S j))
    (hS : ∀ j, (P (kk j)).map (S j) = Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) :
    MeasurePreserving (fun ω : GridSpace ι n Ωs => (Sum.elim (fun p : Fin n × ι => ω.2.1 p.1 p.2)
        (fun p : Fin J × ℕ => S p.1 (ω.1 (kk p.1)) p.2) : (Fin n × ι) ⊕ (Fin J × ℕ) → ℝ))
      (gridMeasure P) (Measure.infinitePi fun _ => gaussianReal 0 1) := by
  have := run_std_prob ι
  have h1 : MeasurePreserving (fun (s : ∀ k, Ωs k) (p : Fin J × ℕ) => S p.1 (s (kk p.1)) p.2)
      (Measure.pi P) (Measure.infinitePi fun _ : Fin J × ℕ => gaussianReal 0 1) := by
    have a1 : MeasurePreserving (fun (s : ∀ k, Ωs k) j => s (kk j)) (Measure.pi P)
        (Measure.pi fun j => P (kk j)) := by
      refine ⟨by fun_prop, ?_⟩
      rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj hkk
    have a2 := measurePreserving_pi (fun j => P (kk j))
      (fun _ : Fin J => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) (f := S)
      fun j => ⟨hSm j, hS j⟩
    have a3 : MeasurePreserving (MeasurableEquiv.curry (Fin J) ℕ ℝ).symm
        (Measure.pi fun _ : Fin J => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
        (Measure.infinitePi fun _ : Fin J × ℕ => gaussianReal 0 1) := by
      refine ⟨MeasurableEquiv.measurable _, ?_⟩
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.infinitePi_map_curry_symm fun (_ : Fin J) (_ : ℕ) => gaussianReal 0 1
    exact (a3.comp a2).comp a1
  have h2 : MeasurePreserving (fun (G : Fin n → ι → ℝ) (p : Fin n × ι) => G p.1 p.2)
      (Measure.pi fun _ : Fin n => stdGauss ι)
      (Measure.infinitePi fun _ : Fin n × ι => gaussianReal 0 1) := by
    have a3 : Measure.map (MeasurableEquiv.curry (Fin n) ι ℝ).symm
        (Measure.pi fun _ : Fin n => stdGauss ι) =
        (Measure.infinitePi fun _ : Fin n × ι => gaussianReal 0 1) := by
      rw [← Measure.infinitePi_map_curry_symm fun (_ : Fin n) (_ : ι) => gaussianReal 0 1]
      simp only [Measure.infinitePi_eq_pi]
      rfl
    exact ⟨by fun_prop, a3⟩
  have h3 : MeasurePreserving (fun q : (∀ k, Ωs k) × (Fin n → ι → ℝ) × (ι → ℝ) => (q.2.1, q.1))
      (gridMeasure P) ((Measure.pi fun _ : Fin n => stdGauss ι).prod (Measure.pi P)) :=
    (Measure.measurePreserving_swap (μ := Measure.pi P)
      (ν := Measure.pi fun _ : Fin n => stdGauss ι)).comp
      ((MeasurePreserving.id _).prod measurePreserving_fst)
  have hs : Measurable fun q : (Fin n × ι → ℝ) × (Fin J × ℕ → ℝ) =>
      (Sum.elim q.1 q.2 : (Fin n × ι) ⊕ (Fin J × ℕ) → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with a | b
    · exact (measurable_pi_apply a).comp measurable_fst
    · exact (measurable_pi_apply b).comp measurable_snd
  exact MeasurePreserving.comp ⟨hs, run_sum_law _⟩ ((h2.prod h1).comp h3)

/-! ### Retries -/

/-- Independent draws from a probability law hit a set of positive mass almost surely. -/
private lemma run_ae_exists {α : Type*} [MeasurableSpace α] (γ : Measure α)
    [IsProbabilityMeasure γ] (S : Set α) (hS : MeasurableSet S) (h0 : γ S ≠ 0) :
    ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => γ), ∃ n, s n ∈ S := by
  have hlt : γ Sᶜ < 1 := by
    rw [prob_compl_eq_one_sub hS]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h0
  have hle : ∀ N : ℕ, (Measure.infinitePi fun _ : ℕ => γ) {s | ¬∃ n, s n ∈ S} ≤ γ Sᶜ ^ N := by
    intro N
    have hsub : {s : ℕ → α | ¬∃ n, s n ∈ S} ⊆ Set.pi (Finset.range N) fun _ => Sᶜ :=
      fun s hs n _ hn => hs ⟨n, hn⟩
    refine (measure_mono hsub).trans_eq ?_
    rw [Measure.infinitePi_pi (fun _ : ℕ => γ) fun _ _ => hS.compl, Finset.prod_const,
      Finset.card_range]
  rw [ae_iff]
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle) zero_le

/-- The first acceptable draw of a stream, measurable in the past `θ`, for an acceptance set of
positive mass: it is acceptable almost surely and its law is dominated. -/
theorem run_retry {Θ α : Type*} [MeasurableSpace Θ] [MeasurableSpace α] (γ : Measure α)
    [IsProbabilityMeasure γ] (𝒜 : Set (Θ × α)) (h𝒜 : MeasurableSet 𝒜)
    (hm : ∀ θ, γ {z | (θ, z) ∈ 𝒜} ≠ 0) :
    ∃ ret : Θ × (ℕ → α) → α, Measurable ret ∧
      (∀ θ, ∀ᵐ s ∂(Measure.infinitePi fun _ : ℕ => γ), (θ, ret (θ, s)) ∈ 𝒜) ∧
      ∀ θ, (Measure.infinitePi fun _ : ℕ => γ).map (fun s => ret (θ, s)) ≪ γ := by
  classical
  let good : Θ × (ℕ → α) → ℕ → Prop := fun x i => (x.1, x.2 i) ∈ 𝒜
  have hgood : ∀ i, MeasurableSet {x | good x i} := fun i =>
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) h𝒜
  have hpick : ∀ x, ∃ i, good x i ∨ ((∀ m, ¬good x m) ∧ i = 0) := by
    intro x
    by_cases h : ∃ i, good x i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr ⟨not_exists.1 h, rfl⟩⟩
  let idx : Θ × (ℕ → α) → ℕ := fun x => Nat.find (hpick x)
  have hidx : Measurable idx := measurable_find hpick fun i => by
    have hnone : MeasurableSet {x | ∀ m, ¬good x m} := by
      rw [show {x | ∀ m, ¬good x m} = ⋂ m, {x | good x m}ᶜ by ext; simp]
      exact MeasurableSet.iInter fun m => (hgood m).compl
    exact (hgood i).union (hnone.inter (MeasurableSet.const (i = 0)))
  have hev : Measurable fun w : (ℕ → α) × ℕ => w.1 w.2 :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hret : Measurable fun x : Θ × (ℕ → α) => x.2 (idx x) :=
    hev.comp (measurable_snd.prodMk hidx)
  refine ⟨fun x => x.2 (idx x), hret, fun θ => ?_, fun θ => ?_⟩
  · filter_upwards [run_ae_exists γ {z | (θ, z) ∈ 𝒜} (measurable_prodMk_left h𝒜) (hm θ)]
      with s hs
    rcases Nat.find_spec (hpick (θ, s)) with h | ⟨h, -⟩
    · exact h
    · obtain ⟨i, hi⟩ := hs
      exact absurd hi (h i)
  · refine Measure.AbsolutelyContinuous.mk fun T hT h0 => ?_
    have h1 : Measurable fun s : ℕ → α => s (idx (θ, s)) := hret.comp measurable_prodMk_left
    change (Measure.infinitePi fun _ : ℕ => γ).map (fun s => s (idx (θ, s))) T = 0
    rw [Measure.map_apply h1 hT]
    refine measure_mono_null (t := ⋃ i : ℕ, {s : ℕ → α | s i ∈ T}) (fun s hs =>
      Set.mem_iUnion.2 ⟨_, hs⟩) (measure_iUnion_null fun i => ?_)
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => γ) i).measure_preimage
      hT.nullMeasurableSet).trans h0

/-! ### Costs -/

/-- The distance to the support of a finite law is below `r` when the open ball of radius `r` has
positive mass. -/
theorem run_suppDist_lt {ι : Type*} [Fintype ι] (σ : Measure (ι → ℝ)) (z : ι → ℝ)
    (r : ℝ) : Host.suppDist σ z < r ↔
      (σ Set.univ = 0 ∧ 0 < r) ∨ 0 < σ {y | Host.eDist z y < r} := by
  have hbd : BddBelow ((fun y => Host.eDist z y) '' σ.support) :=
    ⟨0, by rintro _ ⟨y, -, rfl⟩; exact Real.sqrt_nonneg _⟩
  have hopen : IsOpen {y : ι → ℝ | Host.eDist z y < r} := by
    refine isOpen_lt ?_ continuous_const
    unfold Host.eDist
    fun_prop
  by_cases h0 : σ = 0
  · subst h0
    simp [Host.suppDist]
  have hne : σ.support.Nonempty := Measure.nonempty_support h0
  have h1 : ¬ σ Set.univ = 0 := fun h => h0 (Measure.measure_univ_eq_zero.1 h)
  simp only [h1, false_and, false_or]
  constructor
  · intro h
    obtain ⟨_, ⟨y, hy, rfl⟩, hyr⟩ := exists_lt_of_csInf_lt (hne.image _) h
    exact (Measure.mem_support_iff_forall y).1 hy _ (hopen.mem_nhds hyr)
  · intro h
    have h2 : ({y | Host.eDist z y < r} ∩ σ.support).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      have h3 : {y | Host.eDist z y < r} ⊆ σ.supportᶜ := fun y hy hs =>
        (Set.mem_empty_iff_false y).1 (hc ▸ ⟨hy, hs⟩)
      exact absurd (measure_mono_null h3 Measure.measure_compl_support) h.ne'
    obtain ⟨y, hy, hs⟩ := h2
    exact (csInf_le hbd ⟨y, hs, rfl⟩).trans_lt hy

/-- The cost against the law of a map restricted to a section is measurable in the section and the
point. -/
theorem run_cost_meas {Θ β ι : Type*} [MeasurableSpace Θ] [MeasurableSpace β] [Fintype ι]
    (ν : Measure β) [IsFiniteMeasure ν] (S : Set (Θ × β)) (hS : MeasurableSet S)
    (f : β → ι → ℝ) (hf : Measurable f) :
    Measurable fun p : Θ × (ι → ℝ) =>
      Host.suppDist ((ν.restrict {b | (p.1, b) ∈ S}).map f) p.2 := by
  refine measurable_of_Iio fun r => ?_
  have h1 : (fun p : Θ × (ι → ℝ) =>
      Host.suppDist ((ν.restrict {b | (p.1, b) ∈ S}).map f) p.2) ⁻¹' Set.Iio r =
      {p | (ν {b | (p.1, b) ∈ S} = 0 ∧ 0 < r) ∨
        0 < ν {b | (p.1, b) ∈ S ∧ Host.eDist p.2 (f b) < r}} := by
    ext p
    have hopen : IsOpen {y : ι → ℝ | Host.eDist p.2 y < r} := by
      refine isOpen_lt ?_ continuous_const
      unfold Host.eDist
      fun_prop
    have hSp : MeasurableSet {b | (p.1, b) ∈ S} := measurable_prodMk_left hS
    simp only [Set.mem_preimage, Set.mem_Iio, run_suppDist_lt, Set.mem_ofPred_eq]
    rw [Measure.map_apply hf MeasurableSet.univ, Measure.map_apply hf hopen.measurableSet,
      Set.preimage_univ, Measure.restrict_apply_univ,
      Measure.restrict_apply (hf hopen.measurableSet), Set.inter_comm]
    rfl
  rw [h1]
  have hd : Measurable fun w : (Θ × (ι → ℝ)) × β => Host.eDist w.1.2 (f w.2) := by
    unfold Host.eDist
    fun_prop
  have hS1 : MeasurableSet {w : (Θ × (ι → ℝ)) × β | (w.1.1, w.2) ∈ S} :=
    (show Measurable fun w : (Θ × (ι → ℝ)) × β => (w.1.1, w.2) by fun_prop) hS
  have a1 : Measurable fun p : Θ × (ι → ℝ) => ν {b | (p.1, b) ∈ S} :=
    measurable_measure_prodMk_left hS1
  have a2 : Measurable fun p : Θ × (ι → ℝ) => ν {b | (p.1, b) ∈ S ∧ Host.eDist p.2 (f b) < r} :=
    measurable_measure_prodMk_left (hS1.inter (measurableSet_lt hd measurable_const))
  exact ((a1 (measurableSet_singleton 0)).inter (MeasurableSet.const _)).union
    (measurableSet_lt measurable_const a2)

/-! ### Refreshing a part of the grid space -/

section Refresh

variable {ι : Type*} [Fintype ι] {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]
  (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

/-- The law of the grid space has mass one. -/
theorem run_grid_prob : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
  have := run_std_prob ι
  unfold gridMeasure
  infer_instance

/-- New independent draws from the node `m` on keep the law of the grid space. -/
theorem run_grid_draw (m : ℕ) : MeasurePreserving
    (fun q : GridSpace ι n Ωs × (Fin n → ι → ℝ) =>
      ((q.1.1, (fun i => if (i : ℕ) < m then q.1.2.1 i else q.2 i), q.1.2.2) :
        GridSpace ι n Ωs))
    ((gridMeasure P).prod (Measure.pi fun _ : Fin n => stdGauss ι)) (gridMeasure P) := by
  have := run_std_prob ι
  have h1 := run_pi_mix (fun _ : Fin n => stdGauss ι) fun i => (i : ℕ) < m
  let G := Fin n → ι → ℝ
  let γ : Measure G := Measure.pi fun _ : Fin n => stdGauss ι
  have h2 : MeasurePreserving (fun q : (G × (ι → ℝ)) × G => ((q.1.1, q.2), q.1.2))
      ((γ.prod (stdGauss ι)).prod γ) ((γ.prod γ).prod (stdGauss ι)) := by
    have a1 : MeasurePreserving (fun q : (G × (ι → ℝ)) × G => (q.1.1, q.1.2, q.2))
        ((γ.prod (stdGauss ι)).prod γ) (γ.prod ((stdGauss ι).prod γ)) :=
      measurePreserving_prodAssoc γ (stdGauss ι) γ
    have a2 : MeasurePreserving (fun q : G × (ι → ℝ) × G => (q.1, q.2.2, q.2.1))
        (γ.prod ((stdGauss ι).prod γ)) (γ.prod (γ.prod (stdGauss ι))) :=
      (MeasurePreserving.id γ).prod Measure.measurePreserving_swap
    have a3 : MeasurePreserving (fun q : G × G × (ι → ℝ) => ((q.1, q.2.1), q.2.2))
        (γ.prod (γ.prod (stdGauss ι))) ((γ.prod γ).prod (stdGauss ι)) :=
      (measurePreserving_prodAssoc γ γ (stdGauss ι)).symm
    exact a3.comp (a2.comp a1)
  have h3 : MeasurePreserving (fun q : GridSpace ι n Ωs × G => (q.1.1, q.1.2, q.2))
      ((gridMeasure P).prod γ)
      ((Measure.pi P).prod ((γ.prod (stdGauss ι)).prod γ)) :=
    measurePreserving_prodAssoc (Measure.pi P) (γ.prod (stdGauss ι)) γ
  exact ((MeasurePreserving.id (Measure.pi P)).prod
    ((h1.prod (MeasurePreserving.id (stdGauss ι))).comp h2)).comp h3

/-- A new independent seed at one node keeps the law of the grid space. -/
theorem run_grid_seed (i : Fin (n + 1)) : MeasurePreserving
    (fun q : GridSpace ι n Ωs × Ωs i => ((Function.update q.1.1 i q.2, q.1.2) :
      GridSpace ι n Ωs)) ((gridMeasure P).prod (P i)) (gridMeasure P) := by
  have := run_std_prob ι
  have h1 := run_pi_update P i
  let B := (Fin n → ι → ℝ) × (ι → ℝ)
  let β : Measure B := (Measure.pi fun _ : Fin n => stdGauss ι).prod (stdGauss ι)
  have h2 : MeasurePreserving (fun q : ((∀ k, Ωs k) × B) × Ωs i => ((q.1.1, q.2), q.1.2))
      (((Measure.pi P).prod β).prod (P i)) (((Measure.pi P).prod (P i)).prod β) := by
    have a1 : MeasurePreserving (fun q : ((∀ k, Ωs k) × B) × Ωs i => (q.1.1, q.1.2, q.2))
        (((Measure.pi P).prod β).prod (P i)) ((Measure.pi P).prod (β.prod (P i))) :=
      measurePreserving_prodAssoc (Measure.pi P) β (P i)
    have a2 : MeasurePreserving (fun q : (∀ k, Ωs k) × B × Ωs i => (q.1, q.2.2, q.2.1))
        ((Measure.pi P).prod (β.prod (P i))) ((Measure.pi P).prod ((P i).prod β)) :=
      (MeasurePreserving.id _).prod Measure.measurePreserving_swap
    have a3 : MeasurePreserving (fun q : (∀ k, Ωs k) × Ωs i × B => ((q.1, q.2.1), q.2.2))
        ((Measure.pi P).prod ((P i).prod β)) (((Measure.pi P).prod (P i)).prod β) :=
      (measurePreserving_prodAssoc (Measure.pi P) (P i) β).symm
    exact a3.comp (a2.comp a1)
  exact (h1.prod (MeasurePreserving.id β)).comp h2

end Refresh

/-- The matrices of one join form a standard Borel space. -/
instance run_bk_sb [Finite κ] : StandardBorelSpace (Run_Bk l κ) := by
  have : Countable κ := Finite.to_countable
  have : StandardBorelSpace (Matrix (Site l) (Site l) ℝ) :=
    inferInstanceAs (StandardBorelSpace (Site l → Site l → ℝ))
  exact inferInstanceAs (StandardBorelSpace (κ → _ × _))

end Anderson2D.Assign
