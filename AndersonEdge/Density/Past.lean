module

public import AndersonEdge.Density.Events

/-!
# The estimates of the path are known at the nodes

§39 [sec:determinant]: "the original event still tests all adaptive decisions". Every condition of
the
frame at a late level is an event of the past at the node of the level, as a finite or countable
condition on measurable functions of the state.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Spatial Anderson2D.Forest
open Anderson2D.TwoGauss
open AndersonEdge.Lower

noncomputable section

namespace AndersonEdge

namespace AsmPath

variable {l kt n : ℕ} [NeZero l] [NeZero kt] {Ωs : Fin (n + 1) → Type}
  [∀ k, MeasurableSpace (Ωs k)] {Q : AsmPath l kt n Ωs} {K : StageConst} {H : HostPar}
  {A₀ κ a ε N0 AF D : ℝ} {𝒞 : SiteFam}

/-! ### Choices among countably many values -/

/-- A choice among events by a choice with countably many measurable values. -/
private theorem past_bind_set {α β : Type*} [MeasurableSpace α] [Countable β] {f : α → β}
    (hf : ∀ b, MeasurableSet {a | f a = b}) {p : β → α → Prop}
    (hp : ∀ b, MeasurableSet {a | p b a}) : MeasurableSet {a | p (f a) a} := by
  have e : {a | p (f a) a} = ⋃ b, {a | f a = b} ∩ {a | p b a} := by
    ext a
    simp
  rw [e]
  exact MeasurableSet.iUnion fun b => (hf b).inter (hp b)

/-- A choice among measurable functions by a choice with countably many measurable values. -/
private theorem past_bind {α β γ : Type*} [MeasurableSpace α] [Countable β] [MeasurableSpace γ]
    {f : α → β} (hf : ∀ b, MeasurableSet {a | f a = b}) {g : β → α → γ}
    (hg : ∀ b, Measurable (g b)) : Measurable fun a => g (f a) a :=
  fun s hs => past_bind_set (p := fun b a => g b a ∈ s) hf fun b => hg b hs

/-- A filtered finite set takes a given value on an event if every condition is an event. -/
private theorem past_filter {α β : Type*} [MeasurableSpace α] [Finite β] (X : Finset β)
    (p : α → β → Prop) [∀ a, DecidablePred (p a)] (hp : ∀ y, MeasurableSet {a | p a y})
    (T : Finset β) : MeasurableSet {a | X.filter (p a) = T} := by
  have e : {a | X.filter (p a) = T} = ⋂ y, {a | (y ∈ X ∧ p a y) ↔ y ∈ T} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter]
  rw [e]
  refine MeasurableSet.iInter fun y => ?_
  rw [measurableSet_setOfPred]
  exact (measurable_const.and (measurableSet_setOfPred.1 (hp y))).iff measurable_const

/-! ### The process of §31.2 as a function of the charges -/

/-- The static sets of §31.2 take a given value on an event of the charges. -/
private theorem past_static {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (T : Finset β) : MeasurableSet {a | staticSet Λ ds (B a) j = T} := by
  classical
  unfold staticSet
  induction j generalizing T with
  | zero =>
    simp only [staticSel]
    exact past_filter _ _ (fun x => measurableSet_lt measurable_const (hB x)) T
  | succ j ih =>
    simp only [staticSel]
    refine past_bind_set ih (p := fun X a => X.filter (fun x => Λ.drop * Λ.cut (j + 1) <
      compWeight (distGraph ds (Real.exp (11 * Λ.time (j + 1)))) X (B a) x) = T) fun X => ?_
    refine past_filter _ _ (fun x => measurableSet_lt measurable_const ?_) T
    unfold compWeight
    exact Finset.measurable_sum _ fun y _ => hB y

/-- The graph of the process of §31.2 takes a given value on an event of the charges. -/
private theorem past_graph {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (G : SimpleGraph β) : MeasurableSet {a | actGraph Λ ds (B a) j = G} := by
  unfold actGraph markedTiles
  exact past_bind_set (past_static hB Λ ds Λ.ord) (p := fun C _ =>
    distGraph ds (Real.exp (10 * Λ.time j)) ⊔ SimpleGraph.fromRel (fun x y =>
    j ≤ Λ.ord ∧ x ∈ C ∧ y ∈ C ∧ ds x y ≤ Real.exp (11 * Λ.time j)) = G)
    fun _ => MeasurableSet.const _

/-- Eligibility of a part, §31.2, is an event of the charges. -/
private theorem past_eligible {α β : Type*} [MeasurableSpace α] [Fintype β] {B : α → β → ℝ}
    (hB : ∀ x, Measurable fun a => B a x) (Λ : LevelData) (ds : β → β → ℝ) (j : ℕ)
    (P : Finset β) : MeasurableSet {a | Eligible Λ ds (B a) j P} := by
  unfold Eligible markedTiles
  have h1 : MeasurableSet {a | Disjoint P (staticSet Λ ds (B a) Λ.ord)} :=
    past_bind_set (past_static hB Λ ds Λ.ord) (p := fun C _ => Disjoint P C)
      fun _ => MeasurableSet.const _
  exact h1.inter (measurableSet_le (Finset.measurable_sum _ fun x _ => hB x) measurable_const)

/-! ### The data of the path -/

/-- The nodes of the stages increase, §43.4 [sub:joint-4]. -/
private theorem past_mono (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) : Monotone Q.nd := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases le_or_gt m lastLevel with h | h
  · exact (hQ.nodes.2.1 m h).le
  · rw [hQ.nodes.2.2.2 m h, hQ.nodes.2.2.2 (m + 1) (by omega)]

/-- The charges of (32.4) [eq:L9] are known at every node of a stage. -/
private theorem past_charge (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (m : ℕ) (x : TileIndex kt kt) :
    Measurable[gridPast (Q.nd m)] fun ω => Q.B ω x :=
  (hQ.charge.1 x).mono (gridPast_mono (past_mono hQ (Nat.zero_le m))) le_rfl

/-- The residual of a tile after the change at `i` is known at `i`. -/
private theorem past_resid (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (x : TileIndex kt kt) :
    Measurable[gridPast (Q.nd 1)] fun ω => Q.R 1 ω x := by
  have h1 := (hQ.resid.meas.1 x).mono (gridPast_mono (past_mono hQ (Nat.zero_le 1))) le_rfl
  have h2 := hQ.resid.meas.2.2 x
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
  refine Measurable.of_eval_matrix _ fun y z => ?_
  simp only [AsmPath.R, one_ne_zero, ite_false, Matrix.add_apply, Matrix.diagonal_apply]
  refine h1.eval_matrix.add ?_
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply y).comp h2)
  · exact measurable_const

omit [NeZero l] in
/-- The sum of two real symmetric matrices is real symmetric. -/
private theorem past_sym_add {M N : Matrix (Site l) (Site l) ℂ} (hM : RealSym M)
    (hN : RealSym N) : RealSym (M + N) :=
  ⟨hM.1.add hN.1, fun x z => by rw [Matrix.add_apply, Complex.add_im, hM.2, hN.2, add_zero]⟩

/-- The operator `A − ∑ R_a` after the change at `i` is real symmetric, §25.4
[sub:common-path-4]. -/
private theorem past_sym (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (A : Finset (TileIndex kt kt))
    (ω : GridSpace (Site l) n Ωs) : RealSym (tileOp (Q.R 1 ω) A) := by
  have hR : ∀ x, RealSym (Q.R 1 ω x) := fun x => by
    refine past_sym_add (hQ.resid.real ω x).1 ⟨Matrix.IsHermitian.ext fun y z => ?_,
      fun y z => ?_⟩
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h), star_zero]
    · by_cases h : y = z
      · subst h
        simp
      · rw [Matrix.diagonal_apply_ne _ h, Complex.zero_im]
  have hS : RealSym (∑ x ∈ A, Q.R 1 ω x) :=
    Finset.sum_induction _ (RealSym (l := l)) (fun _ _ => past_sym_add)
      ⟨Matrix.isHermitian_zero, fun _ _ => by simp⟩ fun x _ => hR x
  have h0 : RealSym (Anderson2D.hopping l) := Anderson2D.Probe.realSym_hopping
  unfold tileOp
  exact ⟨h0.1.sub hS.1, fun y z => by rw [Matrix.sub_apply, Complex.sub_im, h0.2, hS.2, sub_zero]⟩

/-- The residual `Δ_S` after the change at `i` is known at `i`. -/
private theorem past_pt (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (S : Finset (TileIndex kt kt)) :
    Measurable[gridPast (Q.nd 1)] fun ω => tilePt (Q.R 1 ω) S := by
  have h := past_resid hQ
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
  unfold tilePt
  refine Measurable.of_eval_matrix _ fun y z => ?_
  simp only [Matrix.sum_apply]
  exact Finset.measurable_sum _ fun x _ => (h x).eval_matrix

/-- The resolvent of the state at the node of a stage from `i` on, for a fixed set of tiles, is
known at the node, §25.4 [sub:common-path-4]. -/
private theorem past_green (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u)
    (A : Finset (TileIndex kt kt)) (r : ℕ) :
    Measurable[gridPast (Q.nd (r + 1))] fun ω => (Q.stAt H 1 (Q.nd (r + 1)) A ω).G := by
  have hR := past_resid hQ
  have hH : Measurable[gridPast (Q.nd 1)] fun ω => tileOp (Q.R 1 ω) A := by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
    unfold tileOp
    refine Measurable.of_eval_matrix _ fun y z => ?_
    simp only [Matrix.sub_apply, Matrix.sum_apply]
    exact measurable_const.sub (Finset.measurable_sum _ fun x _ => (hR x).eval_matrix)
  exact (stateDat_node (Ωs := Ωs) Q.g hu (4 - H.d)
    (hQ.nodes.1.le.trans (past_mono hQ (Nat.zero_le (r + 1))))
    (past_mono hQ (Nat.le_add_left 1 r)) hH (past_sym hQ A)).2.2.2.1

/-- The test before (42.4) [eq:L38] of a level, for fixed sets, is known at its node. -/
private theorem past_passes (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (r : ℕ)
    (A S : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.passes K H r A S ω} := by
  have hG := past_green hQ hu A r
  have hΔ := (past_pt hQ S).mono (gridPast_mono (past_mono hQ (Nat.le_add_left 1 r))) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  exact stateDat_success hG hΔ _ _ _ _

/-- The outstanding set after every level, §31.2, is known at the node of the level. -/
private theorem past_out (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (r : ℕ) :
    ∀ T, MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω r = T} := by
  classical
  induction r with
  | zero =>
    intro T
    have h := past_charge hQ 1
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
    simp only [AsmPath.out]
    exact past_filter _ _ (fun x => measurableSet_lt measurable_const (h x)) T
  | succ r ih =>
    intro T
    have ih' : ∀ T, MeasurableSet[gridPast (Q.nd (r + 2))] {ω | Q.out K H ω r = T} := fun T =>
      gridPast_mono (past_mono hQ (Nat.le_succ (r + 1))) _ (ih T)
    have h := past_charge hQ (r + 2)
    have : Finite (SimpleGraph (TileIndex kt kt)) :=
      Finite.of_injective _ SimpleGraph.adj_injective
    have hp := past_passes hQ hu (r + 1)
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 2))
    simp only [AsmPath.out]
    refine past_bind_set ih' (p := fun A ω => A.filter (fun x =>
      if r + 1 ≤ numOrd then
        Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)
            (partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)) A x) →
          ¬ Q.passes K H (r + 1) A
            (partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)) A x) ω
      else levelCut H.u (r + 1) <
        ∑ y ∈ partOf (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1)) A x, Q.B ω y) = T)
      fun A => ?_
    refine past_bind_set (past_graph h (schedLevels H.u Q.τ) Q.ds (r + 1))
      (p := fun G ω => A.filter (fun x =>
        if r + 1 ≤ numOrd then
          Eligible (schedLevels H.u Q.τ) Q.ds (Q.B ω) (r + 1) (partOf G A x) →
            ¬ Q.passes K H (r + 1) A (partOf G A x) ω
        else levelCut H.u (r + 1) < ∑ y ∈ partOf G A x, Q.B ω y) = T) fun G => ?_
    refine past_filter _ _ (fun x => ?_) T
    by_cases hn : r + 1 ≤ numOrd
    · simp only [hn, ite_true]
      exact MeasurableSet.imp (past_eligible h _ _ _ _) (hp A _).compl
    · simp only [hn, ite_false]
      exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun y _ => h y)

/-- The outstanding set before a late level is known at the node of the level. -/
private theorem past_before (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ}
    (hr1 : 1 ≤ r) (T : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω (r - 1) = T} := by
  have h := past_out hQ hu (r - 1) T
  rw [Nat.sub_add_cancel hr1] at h
  exact gridPast_mono (past_mono hQ (Nat.le_succ r)) _ h

/-! ### The events of a late level -/

/-- The outstanding set after a level is known at the node of the level, §31.2. -/
theorem out_past (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ} (hr : r ≤ lastLevel)
    (A : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.out K H ω r = A} :=
  past_out hQ hu r A

/-- That a part is tested, and that it fails a test at a site, is known at the node of the level,
§25.5 [sub:common-path-5]. -/
theorem fail_past (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ lastLevel) (S : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd (r + 1))] {ω | Q.Tested K H r S ω} ∧
      ∀ q, MeasurableSet[gridPast (Q.nd (r + 1))] (Q.FailAt K H r S q) := by
  classical
  have hA := past_before hQ hu hr1
  have hB := past_charge hQ (r + 1)
  have hΔ := (past_pt hQ S).mono (gridPast_mono (past_mono hQ (Nat.le_add_left 1 r))) le_rfl
  have hG := fun A => past_green hQ hu A r
  have : Finite (SimpleGraph (TileIndex kt kt)) :=
    Finite.of_injective _ SimpleGraph.adj_injective
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  constructor
  · refine past_bind_set hA (p := fun A ω =>
      S ∈ partsIn (actGraph (schedLevels H.u Q.τ) Q.ds (Q.B ω) r) A ∧
        (r = lastLevel ∨ ∑ y ∈ S, Q.B ω y ≤ levelCut H.u r)) fun A => ?_
    refine past_bind_set (past_graph hB (schedLevels H.u Q.τ) Q.ds r)
      (p := fun G ω => S ∈ partsIn G A ∧
        (r = lastLevel ∨ ∑ y ∈ S, Q.B ω y ≤ levelCut H.u r)) fun G => ?_
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).union
      (measurableSet_le (Finset.measurable_sum _ fun y _ => hB y) measurable_const))
  · -- the resolvent after the change on the outstanding set
    have hsum : ∀ A, Measurable fun ω =>
        (Q.stAt H 1 (Q.nd (r + 1)) A ω).G⁻¹ + tilePt (Q.R 1 ω) S := by
      intro A
      have hinv : ∀ M : GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ, Measurable M →
          Measurable fun ω => (M ω)⁻¹ := by
        intro M hM
        refine Measurable.of_eval_matrix _ fun i j => ?_
        have h1 : Measurable fun ω => (M ω).det := (continuous_id.matrix_det).measurable.comp hM
        have h2 : Measurable fun ω => (M ω).adjugate :=
          (continuous_id.matrix_adjugate).measurable.comp hM
        simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
        exact h1.inv.mul h2.eval_matrix
      exact Measurable.of_eval_matrix _ fun x z =>
        (hinv _ (hG A)).eval_matrix.add hΔ.eval_matrix
    have hgB : Measurable fun ω =>
        Return.gB (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω) (tilePt (Q.R 1 ω) S) := by
      refine past_bind hA (g := fun A ω =>
        Return.gB (Q.stAt H 1 (Q.nd (r + 1)) A ω) (tilePt (Q.R 1 ω) S)) fun A => ?_
      unfold Return.gB
      refine Measurable.of_eval_matrix _ fun i j => ?_
      have h1 : Measurable fun ω =>
          ((Q.stAt H 1 (Q.nd (r + 1)) A ω).G⁻¹ + tilePt (Q.R 1 ω) S).det :=
        (continuous_id.matrix_det).measurable.comp (hsum A)
      have h2 : Measurable fun ω =>
          ((Q.stAt H 1 (Q.nd (r + 1)) A ω).G⁻¹ + tilePt (Q.R 1 ω) S).adjugate :=
        (continuous_id.matrix_adjugate).measurable.comp (hsum A)
      simp only [Matrix.inv_def (_ + _), Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact h1.inv.mul h2.eval_matrix
    rintro ⟨b, y⟩
    cases b
    · simp only [FailAt, Bool.false_eq_true, ite_false]
      rw [measurableSet_setOfPred]
      exact measurable_const.and (Measurable.exists fun z => measurable_const.and
        (measurableSet_setOfPred.1
          (measurableSet_lt measurable_const hgB.eval_matrix.norm)))
    · simp only [FailAt, ite_true]
      rw [measurableSet_setOfPred]
      exact measurable_const.and (measurableSet_setOfPred.1
        (measurableSet_lt (Complex.measurable_im.comp hgB.eval_matrix) measurable_const))

/-- The singular values are continuous in the matrix. -/
private theorem past_cont_sv {m : ℕ} (i : ℕ) :
    Continuous fun M : Matrix (Fin m) (Fin m) ℂ => sv M i := by
  open scoped Matrix.Norms.L2Operator in
  have h : Continuous fun M : Matrix (Fin m) (Fin m) ℂ => sv M i := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun M N => ?_).continuous
    have h1 : ∀ X Y : Matrix (Fin m) (Fin m) ℂ, sv X i - sv Y i ≤ ‖X - Y‖ := fun X Y => by
      have h2 := sv_add_le Y (X - Y) i 0
      rw [add_sub_cancel, add_zero, sv_zero_eq_norm] at h2
      linarith
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
    exact ⟨h1 M N, norm_sub_rev M N ▸ h1 N M⟩
  exact h

/-- (38.2) [eq:D11] is a closed condition on the matrix and the weights. -/
private theorem past_closed (k m : ℕ) (g h : ℝ) :
    IsClosed {p : (Fin m → Fin m → ℂ) × (Fin m → ℝ) |
      CenteredBudget k (Matrix.of p.1) p.2 g h} := by
  simp only [CenteredBudget, Set.ofPred_forall]
  refine isClosed_iInter fun D₀ => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  refine (Real.continuous_exp.comp (by fun_prop)).mul (continuous_finsetProd _ fun i _ => ?_)
  refine (past_cont_sv i).comp ?_
  unfold weightA rdiag
  have h1 : Continuous fun p : (Fin m → Fin m → ℂ) × (Fin m → ℝ) =>
      Matrix.diagonal fun i => ((√(p.2 i) : ℝ) : ℂ) :=
    Continuous.matrix_diagonal (by fun_prop)
  have h2 : Continuous fun p : (Fin m → Fin m → ℂ) × (Fin m → ℝ) => Matrix.of p.1 :=
    continuous_fst
  exact continuous_const.add (continuous_const.matrix_mul ((h1.matrix_mul h2).matrix_mul h1))

/-- The failure of (38.2) [eq:D11] at a late level is known at the node of the level: the bound is
asked for a finite number of determinants of measurable matrices on a separable polydisk. -/
theorem growth_past (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (hu : 0 < H.u) (g : ℝ) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r ≤ lastLevel) : MeasurableSet[gridPast (Q.nd (r + 1))] (growthFail Q K H g r) := by
  have htest := fun S => (fail_past hQ hu hr1 hr S).1
  have hA := past_before hQ hu hr1
  have hG := fun A => past_green hQ hu A r
  obtain ⟨St, hSt⟩ := hQ.centers
  have hsite : ∀ S j, Measurable[gridPast (Q.nd (r + 1))] fun ω => Q.Y.site S ω j := fun S j =>
    (hSt.meas S j).1.mono (gridPast_mono (past_mono hQ (Nat.le_add_left 1 r))) le_rfl
  have hwt : ∀ S j, Measurable[gridPast (Q.nd (r + 1))] fun ω => Q.Y.wt S ω j := fun S j =>
    (hSt.meas S j).2.mono (gridPast_mono (past_mono hQ (Nat.zero_le (r + 1)))) le_rfl
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd (r + 1))
  have hM : Measurable fun ω => (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).G :=
    past_bind hA (g := fun A ω => (Q.stAt H 1 (Q.nd (r + 1)) A ω).G) hG
  unfold growthFail
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun f => ?_
  rw [Set.ofPred_and, ← Set.compl_ofPred]
  refine (htest S).inter (MeasurableSet.compl ?_)
  -- the entries at the selected sites, which take finitely many values
  have hC : Measurable fun ω => fun i j : Fin m =>
      (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).G (Q.Y.site S ω (f i))
        (Q.Y.site S ω (f j)) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    refine past_bind (f := fun ω => (Q.Y.site S ω (f i), Q.Y.site S ω (f j)))
      (fun p => ((hsite S (f i)).prodMk (hsite S (f j))) (measurableSet_singleton p))
      (g := fun p ω => (Q.stAt H 1 (Q.nd (r + 1)) (Q.out K H ω (r - 1)) ω).G p.1 p.2)
      fun p => hM.eval_matrix
  have hw : Measurable fun ω => fun i : Fin m => Q.Y.wt S ω (f i) :=
    Measurable.of_eval fun i => hwt S (f i)
  exact (hC.prodMk hw) (past_closed (listCut H.u) m g (volCost H.u)).measurableSet

/-- The charges of a component are known at `i`, (32.4) [eq:L9]. -/
theorem picked_past (hQ : Q.Ok K H A₀ κ 𝒞 a ε N0 AF D) (S : Finset (TileIndex kt kt)) :
    MeasurableSet[gridPast (Q.nd 1)] (Q.Picked H S) := by
  have hB := past_charge hQ 1
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (Q.nd 1)
  unfold Picked
  rw [measurableSet_setOfPred]
  exact measurable_const.and ((measurableSet_setOfPred.1
    (measurableSet_le (Finset.measurable_sum _ fun x _ => hB x) measurable_const)).and
    (Measurable.forall fun x => measurable_const.imp
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hB x)))))

end AsmPath

end AndersonEdge
